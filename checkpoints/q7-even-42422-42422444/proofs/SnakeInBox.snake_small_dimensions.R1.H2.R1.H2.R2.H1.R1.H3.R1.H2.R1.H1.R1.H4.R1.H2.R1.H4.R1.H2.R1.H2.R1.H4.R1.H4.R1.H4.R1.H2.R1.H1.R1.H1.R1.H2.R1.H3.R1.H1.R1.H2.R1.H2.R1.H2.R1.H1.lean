import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 9224480012531250675748) (lf 90117)) (node (lf 97318121824421) (lf 7896026197850478526480) (lf 97318121824421) (lf 97318121824421)) (node (lf 2105521) (lf 9150666044325327929434) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 8559928838321111941132) (lf 6375989279) (lf 6375989279))) (node (node (lf 1812045835) (lf 3424565) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 9371864809538799108124) (lf 3288719405) (lf 3288719405)) (node (lf 7969930299079227113608) (lf 1125988427059118094) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551554600) (lf 90169483231246) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 114910844559501) (lf 3309929) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638307680295) (lf 9150422822457658785832) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 1157533967831318578) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 97866870046746) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10551960982613844549646) (lf 981870486713819164) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16845856923) (lf 9150512902146787754038) (lf 16845856923) (lf 16845856923)) (node (lf 8120901657) (lf 134149546344456) (lf 8120901657) (lf 8120901657)) (node (lf 1702428837122097210) (lf 7748380193164053757978) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 1122437) (lf 3440913) (lf 9224317884044176670758) (lf 1122437)) (node (lf 6789194545579406164104) (lf 8043492068447412797464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125907840344261) (lf 1157503178686709768) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056857) (lf 6125012663782550487052) (lf 1056857) (lf 1056857))) (node (node (lf 95118293082253) (lf 3227973) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 7527046288075924013086) (lf 16174686381) (lf 16174686381)) (node (lf 630853) (lf 13288874054) (lf 630853) (lf 630853)) (node (lf 9150634525732254580904) (lf 8559982882616152113166) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3211639) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 8855419032465845207080) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51132995625029) (lf 1157552660871446598) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150688575524852891828) (lf 97867675353126) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1319057) (lf 981880382318559267) (lf 1319057) (lf 1319057)) (node (lf 16980091067) (lf 8043708259921224646714) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 7305649318299359805448) (lf 67626341195803) (lf 67626341195803)) (node (lf 8389566557) (lf 9076680874462378754074) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1122313) (lf 3440927) (lf 9224263847445717893170) (lf 1122313)) (node (lf 3020201997) (lf 7600770212876601507868) (lf 3020201997) (lf 3020201997)) (node (lf 179226167328839) (lf 1157503178955145228) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 9076536751577721241612) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9961593097067841052682) (lf 3260747) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 133053390684339) (lf 8043618172535514284062) (lf 133053390684339) (lf 133053390684339)) (node (lf 6375989319) (lf 801725399423000602) (lf 6375989319) (lf 6375989319)) (node (lf 17114652847) (lf 8560036925811680657422) (lf 17114652847) (lf 17114652847))) (node (node (lf 50031738724379) (lf 3342715) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9371864818334892130348) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 5239505895649074839560) (lf 14832804037) (lf 14832804037)) (node (lf 136905775308983) (lf 115461874925636) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1026919682631073957) (lf 981896874993221667) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8523341855) (lf 9150548940839411433544) (lf 8523341855) (lf 8523341855)) (node (lf 1126020867820241050) (lf 7748434226463977652232) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17114816759) (lf 7231871364596804927524) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 110512261111943) (lf 3457321) (lf 9076843027138708570180) (lf 110512261111943)) (node (lf 11879702695) (lf 8043591149838238384156) (lf 11879702695) (lf 11879702695)) (node (lf 57729259970569) (lf 9529729038) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 7305793435686459179020) (lf 1908967) (lf 1908967))) (node (node (lf 927837191354310790) (lf 3318163) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103915996995749) (lf 9371927861033094037534) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 1157540563961659428) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 9224254820455253835790) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736280076) (lf 756683904920084496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11585104751533025091610) (lf 9150404814656219037748) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068487) (lf 6567680476157833232392) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 137454523727976) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1035923583082487942) (lf 1117024662070427760) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 499761) (lf 9372062994310682837068) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 8560235080896750436360) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 9002893903664964468772) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 9002812839971183280166) (lf 1106053)) (node (lf 97318121824393) (lf 9150485859658302554128) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 9372063002007264231514) (lf 1630403) (lf 1630403)) (node (lf 17114587355) (lf 84671790792716) (lf 17114587355) (lf 17114587355))) (node (node (lf 221195) (lf 3391803) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 8043735265026314502172) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443753096) (lf 11007172644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 108861181181966) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7674638256168252833928) (lf 3244397) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544570728498) (lf 7600959370658021179432) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 185823505580115) (lf 1157552659529269298) (lf 185823505580115) (lf 185823505580115)) (node (lf 134706483601589) (lf 127553684439066) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999887088878043278) (lf 878304192522305566) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4094124077) (lf 9298122883533751631926) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 6125012661583527231496) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 9224119719063502241818) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 9076897053841562697766) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 9371864807339775852568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747289221) (lf 693629111620550664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 7748326142271943819276) (lf 1827025) (lf 1827025))) (node (node (lf 112711552835717) (lf 3211591) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 6862999530218191224862) (lf 1466419) (lf 1466419)) (node (lf 5167947789) (lf 15570575464) (lf 5167947789) (lf 5167947789)) (node (lf 8389533741) (lf 6125057700878335901710) (lf 8389533741) (lf 8389533741))) (node (node (lf 10330573028833030774792) (lf 3342711) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639543) (lf 9298239969427482083368) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 1157560357452955718) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511255) (lf 127554489745446) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1351717) (lf 918841538581725238) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 8855401027962940342330) (lf 12684992669) (lf 12684992669)) (node (lf 8255135771) (lf 9076536749378697986056) (lf 8255135771) (lf 8255135771)) (node (lf 139105067245757) (lf 9002902905366661087258) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 9224416969833048768562) (lf 22541666230281)) (node (lf 12684992677) (lf 8855148809891132719132) (lf 12684992677) (lf 12684992677)) (node (lf 118210990497927) (lf 738678858970333196) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 7305658327697637818380) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387271) (lf 3490127) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864371) (lf 9371783745845017919518) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448519) (lf 891797393312587802) (lf 14027448519) (lf 14027448519)) (node (lf 139654084739246) (lf 7231925395697705566222) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 10404368998033204142090) (lf 3506557) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16711622809) (lf 9298239971626505338924) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 6124949611188743929864) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 137452107808836) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368103) (lf 1144026463994478627) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 9298276015816687157320) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 9224173752363426136072) (lf 6241869901) (lf 6241869901)) (node (lf 140204578693311) (lf 9002758795676143108132) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 110512261111941) (lf 3359023) (lf 9224480030123436720196) (lf 110512261111941)) (node (lf 11879702695) (lf 7379535384781250838556) (lf 11879702695) (lf 11879702695)) (node (lf 128106595147973) (lf 747686058359308302) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023655) (lf 9224254819355742208012) (lf 2023655) (lf 2023655))) (node (node (lf 44531361898509) (lf 3473761) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 7379472340983537303592) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 1157562554194542628) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 9076689875064563744782) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345243) (lf 927820693310300176) (lf 14832345243) (lf 14832345243)) (node (lf 12685107355) (lf 8855419039062914973748) (lf 12685107355) (lf 12685107355)) (node (lf 1108004270019068102) (lf 8559928836122088685576) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641238713) (lf 6125057707475405668378) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26940786663461) (lf 1135043453861691427) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564857) (lf 9372081009808703979598) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 9076842994153359736840) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1089541) (lf 3293453) (lf 7748515307749944885286) (lf 1089541)) (node (lf 128104447402121) (lf 9372080975723843518480) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734143692805) (lf 9372081032898448162936) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967038111) (lf 107761535320076) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957921293) (lf 3408193) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 9150566931048665137180) (lf 7583703081) (lf 7583703081)) (node (lf 6107553803) (lf 11141128230) (lf 6107553803) (lf 6107553803)) (node (lf 128108474212521) (lf 135249460641806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12147990661) (lf 3441009) (lf 12147990661) (lf 12147990661)) (node (lf 105015642841255) (lf 8855355982071061905448) (lf 105015642841255) (lf 105015642841255)) (node (lf 133605361377491) (lf 1157533969039278148) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205941) (lf 91270471270436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1318945) (lf 981891932425502760) (lf 1318945) (lf 1318945)) (node (lf 4094074909) (lf 9372026953419035902006) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 7748326140072920563720) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663316666) (lf 8560090975604278968346) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 8560172053591711318066) (lf 13221798021)) (node (lf 12483674284) (lf 6198817663272125448220) (lf 12483674284) (lf 12483674284)) (node (lf 8412634141899923931268) (lf 882780302412906504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810641) (lf 9224065668171392303116) (lf 1810641) (lf 1810641))) (node (node (lf 918828891648401540) (lf 3342663) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1378133375302656034) (lf 8043600158137004769310) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 990906280989720716) (lf 16510099574) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 200119438671916) (lf 8560027918612425900046) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 119309428007049) (lf 3449251) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 9372080988917983051816) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 1157560358258262098) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537923154006) (lf 107764085456946) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10773096719422698307588) (lf 1135007169977434147) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4228341807) (lf 9371927876426256826426) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 7305658325498614562824) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609204125884) (lf 9002956948562189631514) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 9740061028098951421956) (lf 3326245) (lf 9002902928456405270596) (lf 9740061028098951421956)) (node (lf 103915460010125) (lf 6862945485923151052828) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 1157532865769537548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 133056343867586) (lf 9224119711366920847372) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 113811198713999) (lf 3277139) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363464596172608782372) (lf 9150503881753393463326) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609439662223) (lf 1157559254988521498) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 9002812826777043746830) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624059232307) (lf 7896026214343152943150) (lf 67624059232307) (lf 67624059232307)) (node (lf 65426781003847) (lf 7748263089678137262088) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 135253218738246) (lf 2039929) (lf 2039929))) (node (node (lf 1324087979945549858) (lf 981902372551442467) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12819226783) (lf 9371900864724097204300) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 9002893888271801679880) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3506479) (lf 9224317901636362715206) (lf 110512261243017)) (node (lf 1433767) (lf 8043618171436002656284) (lf 1433767) (lf 1433767)) (node (lf 128107668906183) (lf 891801246435426318) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 9076689873965052117004) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849055752) (lf 3162467) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443187381) (lf 7379517376979811090472) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 1157540564095877158) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 9076743918260092289038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684861581) (lf 981868287690563608) (lf 12684861581) (lf 12684861581)) (node (lf 105015911276699) (lf 8855337975369133785142) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401673) (lf 84671522357256) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 7748371185964799000602) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 26940786663433) (lf 5829873768000938803216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548473) (lf 8855419057754612645974) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 78074720927756) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 8560235096289913225252) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 2483134469) (lf 3244303) (lf 7748524314949199642662) (lf 2483134469)) (node (lf 128105521160357) (lf 7600761203478323494936) (lf 128105521160357) (lf 128105521160357)) (node (lf 1459208065542299652) (lf 141303619682337) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778329) (lf 134149814779916) (lf 778329) (lf 778329))) (node (node (lf 81000833945388945089052676) (lf 3522881) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 9372026939125384740892) (lf 11879702673) (lf 11879702673)) (node (lf 181425459003402) (lf 11946434610) (lf 181425459003402) (lf 181425459003402)) (node (lf 136904835670185) (lf 6567734522651896659982) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 116558702772356) (lf 3539313) (lf 116558702772356) (lf 116558702772356)) (node (lf 9076653869361651925158) (lf 9150512894450206359592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089990970954113218) (lf 1157560357318737988) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664330421) (lf 115459727441956) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270353) (lf 981879282806915107) (lf 270353) (lf 270353)) (node (lf 8389107741) (lf 8043681238323460374586) (lf 8389107741) (lf 8389107741)) (node (lf 6241869907) (lf 9224065665972369047560) (lf 6241869907) (lf 6241869907)) (node (lf 8389615733) (lf 7305793443383040573466) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 11208351879) (lf 3326235) (lf 7748524321546269409330) (lf 11208351879)) (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 1098953083653988360) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 7305649320498383061004) (lf 2105561) (lf 2105561))) (node (node (lf 25840603766799) (lf 3539273) (lf 25840603766799) (lf 25840603766799)) (node (lf 133603213631667) (lf 7527109338470707314718) (lf 133603213631667) (lf 133603213631667)) (node (lf 990906280989720716) (lf 1157515274522755098) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114734799) (lf 6567788565847425204238) (lf 17114734799) (lf 17114734799))) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639145) (lf 8043618180232095678508) (lf 12416639145) (lf 12416639145)) (node (lf 14295916741) (lf 1126027460996972648) (lf 14295916741) (lf 14295916741)) (node (lf 140204444672243) (lf 134152364916786) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 95119098552453) (lf 981894675969933347) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 9371864833728054919240) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051474) (lf 9076545756577952743432) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14093889002893577470014) (lf 9224416956638909235226) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 92918464454791) (lf 3260711) (lf 9002956971651933814852) (lf 92918464454791)) (node (lf 1360121175547961382) (lf 6715398554930970476572) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 48933166964805) (lf 1157540562351046668) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 8560090967907697573900) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908614) (lf 3539285) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11363716799950966136868) (lf 8043744273325080887326) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465229) (lf 1157562553523453978) (lf 5436465229) (lf 5436465229)) (node (lf 16174948529) (lf 7748515294555805351950) (lf 16174948529) (lf 16174948529))) (node (node (lf 119859250970779) (lf 3539327) (lf 119859250970779) (lf 119859250970779)) (node (lf 67624193450011) (lf 9371864819434403758126) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415315) (lf 9224002615577585745928) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 135254024044626) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 127005338443943) (lf 1135026961187029027) (lf 127005338443943) (lf 127005338443943)) (node (lf 516157) (lf 9150666036628746534988) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 8560181037701221892104) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 9224173767756588924964) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7379454317793297612932) (lf 3277107) (lf 9224480031222948347974) (lf 7379454317793297612932)) (node (lf 105015105872015) (lf 9371783744745506291740) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 1157552657113350158) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 9076842996352382992396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 97316511015049) (lf 3309923) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424759972) (lf 9371765736944066543656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 1125991177113255974) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 9076897040647423164430) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696870927) (lf 878297595318222876) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001528610971) (lf 9150503894947532996662) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 107761266884616) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 9224110711864247484442) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 89462576903014139050622984) (lf 6715326490739862650896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1515697) (lf 9298239994716249522262) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 6567680478356856487948) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 9076843009546522525732) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7231925408891845099558) (lf 286725)) (node (lf 101716168335525) (lf 9150404794865009737744) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105505) (lf 9298239996915272777818) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 9002650696090946486284) (lf 8523603999) (lf 8523603999))) (node (node (lf 106507) (lf 3359031) (lf 106507) (lf 106507)) (node (lf 3288719401) (lf 7896134290838605381660) (lf 3288719401) (lf 3288719401)) (node (lf 8560226109437932765320) (lf 1157562552718147598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598065704) (lf 91268994875406) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 6493974569610265067656) (lf 3342697) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65424633258023) (lf 9297996775047603634216) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 945853789087875122) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 107762474844186) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 105014032031887) (lf 981891931620196380) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 9371900852629469298742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 135249057988616) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936633724986) (lf 8560036932408750424090) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 9003056034351061729318) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 7896026202248525037592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377215173) (lf 9127075848) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 6567734521552385032204) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112710479126669) (lf 3293509) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653521) (lf 8043555122140730982430) (lf 11879653521) (lf 11879653521)) (node (lf 5167947789) (lf 17248600134) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579047833768) (lf 9002704740385986658318) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1261056276323049480) (lf 3252619) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1515577) (lf 9150566937645734903848) (lf 1515577) (lf 1515577)) (node (lf 64327672045651) (lf 1098987168514752545) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298262528114529304756) (lf 107763280150566) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 981891932828155950) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 8043735281518988918842) (lf 12685058221) (lf 12685058221)) (node (lf 8255135827) (lf 7748371176069194350600) (lf 8255135827) (lf 8255135827)) (node (lf 8389566525) (lf 9224254827052323602458) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 13745036271621) (lf 3490079) (lf 8560235103986494619698) (lf 13745036271621)) (node (lf 11068316686594672459788) (lf 7822131141761518780444) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 118211393167559) (lf 10805673996) (lf 118211393167559) (lf 118211393167559)) (node (lf 2900002) (lf 9224110704167666089996) (lf 2900002) (lf 2900002))) (node (node (lf 9961593105863934074890) (lf 3293515) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 133053390700723) (lf 8855274911780210950174) (lf 133053390700723) (lf 133053390700723)) (node (lf 5302181903) (lf 801725404724740122) (lf 5302181903) (lf 5302181903)) (node (lf 15503843503) (lf 9002758783581515202574) (lf 15503843503) (lf 15503843503))) (node (node (lf 50029859659787) (lf 3391869) (lf 50029859659787) (lf 50029859659787)) (node (lf 16711622837) (lf 8855419034664868462636) (lf 16711622837) (lf 16711622837)) (node (lf 16443482325) (lf 76974940848136) (lf 16443482325) (lf 16443482325)) (node (lf 140204310192311) (lf 127556503011396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026915284316102788) (lf 981896882039767116) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819325111) (lf 8855419050058031251528) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868826) (lf 8560090965708674318344) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204578889919) (lf 7305658340891777351716) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 84122371432581) (lf 3506473) (lf 9224416979728653418564) (lf 84122371432581)) (node (lf 11879702671) (lf 6863008536317934354460) (lf 11879702671) (lf 11879702671)) (node (lf 99135754527527676485861384) (lf 10805690382) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 7748515293456293724172) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 12685058227) (lf 9298239963929923944478) (lf 12685058227) (lf 12685058227)) (node (lf 7583965261) (lf 1157552658589745188) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 7748524301755060109326) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020239958028) (lf 783705503086960656) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107379) (lf 9371765743541136310324) (lf 12685107379) (lf 12685107379)) (node (lf 9076798002144061571270) (lf 7231763262812585050120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 135256305746036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035927981128999046) (lf 1135039055815114787) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 466993) (lf 9372081008709192351820) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 9002956938666584981512) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 9076680879959936892964) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 9076599816266155704358) (lf 1597573)) (node (lf 128104984289447) (lf 9371864802941729341456) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728707) (lf 9298276037806919712880) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 90169349013516) (lf 14967070879) (lf 14967070879))) (node (node (lf 1155085) (lf 3473723) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 8043744272225569259548) (lf 3288702993) (lf 3288702993)) (node (lf 6107553869) (lf 17248321572) (lf 6107553869) (lf 6107553869)) (node (lf 132506789388489) (lf 115458251046926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12147990681) (lf 3309933) (lf 12147990681) (lf 12147990681)) (node (lf 101717107957927) (lf 7896107275837910876200) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505596499) (lf 1157559256599134258) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 134150754304026) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 999903581619609754) (lf 981871586225446942) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4094124061) (lf 9371909859828724056118) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 6567734519353361776648) (lf 14564368585) (lf 14564368585)) (node (lf 138005018534075) (lf 7231925402294775332890) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 9224471006431507546150) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 8855419023669752184856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125907840311429) (lf 693629118063001608) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 8559982881516640485388) (lf 2105567) (lf 2105567))) (node (node (lf 112711552966797) (lf 3227975) (lf 112711552966797) (lf 112711552966797)) (node (lf 32439284441139) (lf 8043591150937750011934) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724033677) (lf 17248878696) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583932461) (lf 7231862345302922264590) (lf 7583932461) (lf 7583932461))) (node (node (lf 12416393353) (lf 3375481) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 9372026945722454507560) (lf 3825639465) (lf 3825639465)) (node (lf 12544308438262711230532) (lf 1157562556476244038) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511223) (lf 134151559610406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29140078370853) (lf 963877534855512118) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 8855419042361449857082) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 9224110701968642834440) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 9076689881661633511450) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 40133852274697) (lf 3227941) (lf 9224480020227832070194) (lf 40133852274697)) (node (lf 11611185293) (lf 9150296715071022415900) (lf 11611185293) (lf 11611185293)) (node (lf 118211393151111) (lf 1157515273583230988) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 7748380185467472363532) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431687) (lf 3162451) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834789) (lf 8043681222930297585694) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858267791) (lf 1157533966220705818) (lf 114912858267791) (lf 114912858267791)) (node (lf 131956832059566) (lf 7305712371992677990414) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 10404369013426366930954) (lf 3539325) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9150418326558640242840) (lf 9372026947921477763116) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106587207) (lf 6567671468958578475016) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 115462009143366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30239724216359) (lf 1144026468625399884) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 9372062992111659581512) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 7305793433487435923464) (lf 8389369947) (lf 8389369947)) (node (lf 17114783935) (lf 9076545771971115532324) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 92919001391241) (lf 3408175) (lf 8560235114981610897478) (lf 92919001391241)) (node (lf 11879702671) (lf 7600896313666168111132) (lf 11879702671) (lf 11879702671)) (node (lf 110514274869385) (lf 1157516373229092878) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892551) (lf 7748524300655548481548) (lf 1892551) (lf 1892551))) (node (node (lf 44533509398537) (lf 3490145) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154611) (lf 7822194198753371848744) (lf 16443154611) (lf 16443154611)) (node (lf 7583965201) (lf 1157522971909570598) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9224263827654508593166) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914386186381) (lf 981863889644052496) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845873339) (lf 9372026952319524274228) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568621101254) (lf 9002650693891923230728) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812360920) (lf 6567779565245240213530) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31338833174565) (lf 1135043458626453624) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564849) (lf 9150666041026793046100) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 9224416946743304585224) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 9002902910864219226148) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 872488965) (lf 3326221) (lf 8560172046994641551398) (lf 872488965)) (node (lf 97318121808009) (lf 5829873772398985314328) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412128261) (lf 88520216551438) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587343) (lf 108861046964236) (lf 17114587343) (lf 17114587343))) (node (node (lf 42333143965709) (lf 3440961) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 9298140883638609985564) (lf 7583703057) (lf 7583703057)) (node (lf 181425459019852) (lf 17248337958) (lf 181425459019852) (lf 181425459019852)) (node (lf 136905372803273) (lf 137448483930126) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295474309) (lf 3457393) (lf 14295474309) (lf 14295474309)) (node (lf 135801968418983) (lf 9298077839840896450600) (lf 135801968418983) (lf 135801968418983)) (node (lf 981902380739748034) (lf 1157540566109143108) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641074869) (lf 97867541135396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270367) (lf 1080956277062172707) (lf 270367) (lf 270367)) (node (lf 8389107765) (lf 9298276005921082507318) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 8559982879317617229832) (lf 14564270233) (lf 14564270233)) (node (lf 1135045111048782010) (lf 9002812833374113513498) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 9002893911361545863218) (lf 9597689991)) (node (lf 1425580) (lf 6346391615862070296604) (lf 1425580) (lf 1425580)) (node (lf 8412670170696942895236) (lf 1157532865501102088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105565) (lf 6125057699778824273932) (lf 2105565) (lf 2105565))) (node (node (lf 918828892453732493) (lf 3375433) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1378133375436873762) (lf 9150404802561591132190) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 114362968211596) (lf 17248993398) (lf 114362968211596) (lf 114362968211596)) (node (lf 200118633070636) (lf 9002749776382260445198) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 972878685320454280) (lf 3473785) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8120639529) (lf 7896026213243641315372) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 1157562557281550418) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537923153974) (lf 108863597101106) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10773132748219717271556) (lf 1144021519950659638) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4228341791) (lf 9298239979323086733370) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 7748380183268449107976) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 9076743924857162055706) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205152083120300036) (lf 3162407) (lf 9076689904751377694788) (lf 9740205152083120300036)) (node (lf 846773498580074636) (lf 8043537106642709839900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8486466157489704943750) (lf 891789696731193356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 7231925394598193938444) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3293523) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 9371864810638310735902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893165199) (lf 1157560354500165658) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161131920359472) (lf 9076599803072016171022) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 102265185861787) (lf 3441023) (lf 102265185861787) (lf 102265185861787)) (node (lf 67624059232283) (lf 8043618181331607306286) (lf 67624059232283) (lf 67624059232283)) (node (lf 12618104422856315822162) (lf 8559919828922833928200) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440393833) (lf 137452242026566) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1324087980348203042) (lf 981902379597906006) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 17114325167) (lf 9371909871923351961676) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 9076680864566774104072) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 7748434241857140441124) (lf 1056895) (lf 1056895)))) (node (node (node (lf 6198790635083801870468) (lf 3162419) (lf 9076843028238220197958) (lf 6198790635083801870468)) (node (lf 12819226767) (lf 8855274910680699322396) (lf 12819226767) (lf 12819226767)) (node (lf 128106595147913) (lf 945844441963970574) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8560235083095773691916) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3195235) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058213) (lf 7896026211044618059816) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 1157552658723962918) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 9003056021156922195982) (lf 2007157) (lf 2007157))) (node (node (lf 14832345229) (lf 1134990677302861848) (lf 14832345229) (lf 14832345229)) (node (lf 138001528610995) (lf 9150485880549023481910) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901719) (lf 90169080578056) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 8560027925209495666714) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128487) (lf 6715317483540607893520) (lf 57727649128487) (lf 57727649128487)) (node (lf 1548465) (lf 9150566962934502342742) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 5682236762817187397644) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 9002956954059747770404) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 4630618117) (lf 3293455) (lf 9076689888258703278118) (lf 4630618117)) (node (lf 128104447385737) (lf 8043483061248158040088) (lf 128104447385737) (lf 128104447385737)) (node (lf 1459212463588810756) (lf 137449759055994) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 778321) (lf 135249326424076) (lf 778321) (lf 778321))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 6862945487022662680606) (lf 16174686383) (lf 16174686383)) (node (lf 181425459019786) (lf 17248436274) (lf 181425459019786) (lf 181425459019786)) (node (lf 9150666052579048063176) (lf 7231817309306648477710) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 116560313417880) (lf 3178869) (lf 116560313417880) (lf 116560313417880)) (node (lf 1107989974287311026) (lf 8043744278822639026216) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1744981) (lf 1126007669787672644) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 134151425392676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319071) (lf 981891932693938220) (lf 1319071) (lf 1319071)) (node (lf 12685107381) (lf 8043699252721969889338) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 6125057697579801018376) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084797) (lf 7748515301152875118618) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 8560181060790966075442) (lf 13355835527)) (node (lf 3288703013) (lf 6862900449926877265948) (lf 3288703013) (lf 3288703013)) (node (lf 1468220762757857351) (lf 1157559253780561928) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 7748371178268217606156) (lf 1777825) (lf 1777825))) (node (node (lf 43432789811215) (lf 3162443) (lf 43432789811215) (lf 43432789811215)) (node (lf 102266796671155) (lf 7600896314765679738910) (lf 102266796671155) (lf 102266796671155)) (node (lf 1695823) (lf 747682203089248282) (lf 1695823) (lf 1695823)) (node (lf 17114734767) (lf 7231871352502177021966) (lf 17114734767) (lf 17114734767))) (node (node (lf 50029859676187) (lf 3219847) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639129) (lf 8043699245025388494892) (lf 12416639129) (lf 12416639129)) (node (lf 16443416787) (lf 1157562558757945448) (lf 16443416787) (lf 16443416787)) (node (lf 136905775538391) (lf 135251876560946) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125905692598437) (lf 1117002666804314147) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341879) (lf 8855365006862502707272) (lf 8523341879) (lf 8523341879)) (node (lf 999920078253867162) (lf 9224119709167897591816) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 115457138711704186634616894) (lf 9076897047244492931098) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110510650499207) (lf 3309863) (lf 9076743947946906239044) (lf 110510650499207)) (node (lf 1360113478899384334) (lf 6862972507520915324956) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 57729259987013) (lf 1157552656979132428) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 9002812825677532119052) (lf 16443547813) (lf 16443547813))) (node (node (lf 927828394321764486) (lf 3359063) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716973740197) (lf 8855419026968287068190) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 1157522971775352868) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011328954544) (lf 8560172033800502018062) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1286173) (lf 119859854393379) (lf 1286173) (lf 1286173)) (node (lf 67623924949019) (lf 8043708253324154880046) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976631495) (lf 78074452492296) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 137453047332946) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059360903) (lf 1135026965952036954) (lf 100617059360903) (lf 100617059360903)) (node (lf 516153) (lf 9298239989218691383372) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 9002902895471056437256) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 7305793448880598712356) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7379454317793767399558) (lf 3309875) (lf 9003056058540317540434) (lf 7379454317793767399558)) (node (lf 12819226791) (lf 8043681221830785957916) (lf 12819226791) (lf 12819226791)) (node (lf 119310502109321) (lf 1098966829294845966) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 9224416948942327840780) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697059465) (lf 3342691) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 7379535391378320605224) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 1157562554328760358) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 9224470993237368012814) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52228882915343) (lf 878301993364799516) (lf 52228882915343) (lf 52228882915343)) (node (lf 12550824091) (lf 9371864823832450269238) (lf 12550824091) (lf 12550824091)) (node (lf 5973385241) (lf 108860778528776) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 6567788572444494970906) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 89464347826477860678582308) (lf 6862900443329807499280) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1515681) (lf 9372026971011221946454) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 7231763265011608305676) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 9224416962136467374116) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286731) (lf 3383707) (lf 7305712385186817523750) (lf 286731)) (node (lf 92919941079177) (lf 9371765723749927010320) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 9076437672385918910476) (lf 14967070935) (lf 14967070935))) (node (node (lf 1812062219) (lf 3424567) (lf 1812062219) (lf 1812062219)) (node (lf 3288719377) (lf 8043708243428550230044) (lf 3288719377) (lf 3288719377)) (node (lf 8560262138234951729288) (lf 10805788698) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 97866064740366) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 9371783751342576058408) (lf 65425170161703) (lf 65425170161703)) (node (lf 1522266157846528083) (lf 1157540564901183538) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 108861986488346) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122606218076303) (lf 1134992876326117404) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 8855401025763917086774) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 137448081276936) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 9002758790178584969242) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 9076843010646034153510) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 9371765728147973521432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111478853765) (lf 10805641224) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827037) (lf 7231817308207136849932) (lf 1827037) (lf 1827037))) (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 6862972508620426952734) (lf 16174686377) (lf 16174686377)) (node (lf 761933) (lf 14094180434) (lf 761933) (lf 761933)) (node (lf 9150666052578913616040) (lf 9076491716680959082510) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1261056277933719577) (lf 3277175) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 3825655861) (lf 9298140890235679752232) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 1098987169387544646) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040562678857908) (lf 108862791794726) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 319523) (lf 981883680853491747) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 8855392020763685584954) (lf 12685058205) (lf 12685058205)) (node (lf 6107586587) (lf 8560027915313891016712) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792889672658288700) (lf 7748524308352129875994) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40133315338245) (lf 3522847) (lf 9076743938051301589042) (lf 40133315338245)) (node (lf 11879686309) (lf 7895918118056491204636) (lf 11879686309) (lf 11879686309)) (node (lf 113812943986823) (lf 17248124940) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 6567788564747913576460) (lf 1892581) (lf 1892581))) (node (node (lf 9961593105864873598986) (lf 3342667) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1482805) (lf 9150422816960100646942) (lf 1482805) (lf 1482805)) (node (lf 6375989263) (lf 1157522971104264218) (lf 6375989263) (lf 6375989263)) (node (lf 17114456239) (lf 9076545759876487626766) (lf 17114456239) (lf 17114456239))) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 9298140892434703007788) (lf 12416524441) (lf 12416524441)) (node (lf 16443416773) (lf 5682227753418909384712) (lf 16443416773) (lf 16443416773)) (node (lf 9372063017957968363734) (lf 134153572876356) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026919682362613892) (lf 1080976068271767587) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819325103) (lf 9298239987019668127816) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 9002812823478508863496) (lf 1810525) (lf 1810525)) (node (lf 17114816735) (lf 7748380198661611896868) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 92918464454789) (lf 3522857) (lf 9076897070334237114436) (lf 92918464454789)) (node (lf 1450159) (lf 8043600157037493141532) (lf 1450159) (lf 1450159)) (node (lf 114912455614661) (lf 17248141326) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 8560172032700990390284) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3408225) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460787) (lf 9372026940224896368670) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448785) (lf 1157560355171254308) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 8560181040999756775438) (lf 16846348531) (lf 16846348531))) (node (node (lf 10537361549) (lf 900799095143424016) (lf 10537361549) (lf 10537361549)) (node (lf 103916399648923) (lf 8043618184630142189620) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917878962176198) (lf 7305550239107557474312) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775325369) (lf 137455329034356) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1035927981531652230) (lf 1135039060579942512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 96718788214909369626001440) (lf 9150666037728258162766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 9076743914961557405704) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 9224254832549881741348) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 9224173768856100552742) (lf 1597575)) (node (lf 101716168335497) (lf 8043708236831480463376) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 9372063014101892137072) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 91268860657676) (lf 14967038159) (lf 14967038159))) (node (node (lf 15944059559941) (lf 3350935) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583703085) (lf 8855401011470265925660) (lf 7583703085) (lf 7583703085)) (node (lf 5302231051) (lf 11140382753) (lf 5302231051) (lf 5302231051)) (node (lf 132506789388457) (lf 127552879132686) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14295474329) (lf 3342701) (lf 14295474329) (lf 14295474329)) (node (lf 135802102669491) (lf 8043681228427855724584) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410953392339) (lf 1157560356110778418) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 135250265948186) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140627843104910) (lf 981891931754414110) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389107771) (lf 8855419040162426601526) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 7231817306008113594376) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663513306) (lf 7305712378589747757082) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 1351813) (lf 3424537) (lf 7305793456577180106802) (lf 1351813)) (node (lf 12550791341) (lf 9372026936926361485336) (lf 12550791341) (lf 12550791341)) (node (lf 8412670172896167502018) (lf 1157516372826439688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826977) (lf 9002704739286475030540) (lf 1826977) (lf 1826977))) (node (node (lf 774704907479523460) (lf 3260743) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11289668611578937106466) (lf 6863008537417445982238) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 121509793800333) (lf 16375881844) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389238829) (lf 7305649321597894688782) (lf 8389238829) (lf 8389238829))) (node (node (lf 14563877001) (lf 3408249) (lf 14563877001) (lf 14563877001)) (node (lf 3825639449) (lf 9298275998224501112872) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 1157552661676752978) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 135251071254566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139809902597) (lf 981884780365135907) (lf 29139809902597) (lf 29139809902597)) (node (lf 16980091037) (lf 9150566947541339553850) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 6567788562548890320904) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975676) (lf 9224263834251578359834) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 40134926016521) (lf 3260709) (lf 7748524331441874059332) (lf 40134926016521)) (node (lf 12684992653) (lf 9297870667660967264284) (lf 12684992653) (lf 12684992653)) (node (lf 8486466157489772093634) (lf 1157516373094875148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 8560036924712169029644) (lf 1892547) (lf 1892547))) (node (node (lf 96217938927759) (lf 3195219) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325524299827) (lf 9150485867354883948574) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448463) (lf 1157540563290570778) (lf 14027448463) (lf 14027448463)) (node (lf 139654084542638) (lf 7748434229762512535566) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 7231754255613330292744) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372063017957162926262) (lf 127556637229126) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10846928735012546469922) (lf 981897974504865827) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12819292319) (lf 9372081006510169096264) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 7748515291257270468616) (lf 6241869853) (lf 6241869853)) (node (lf 140204310257855) (lf 9224119724561060380708) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 110511187435657) (lf 3440943) (lf 9002956972751445442630) (lf 110511187435657)) (node (lf 12819226791) (lf 7822257242551085383708) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035271) (lf 882783596853862414) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892519) (lf 8560181039900245147660) (lf 1892519) (lf 1892519))) (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 8855211866882985787432) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 1157532867514368038) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 8560235084195285319694) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506572230797) (lf 1134986279256350736) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 8043618185729653817398) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108007568553951430) (lf 9076437670186895654920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812229816) (lf 7231862351899992031258) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 22542605918217) (lf 1144052856904466556) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564833) (lf 9372026969911710318676) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 9076897037348888281096) (lf 16980353181) (lf 16980353181)) (node (lf 3252619) (lf 9076689887159191650340) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 2483101701) (lf 3162383) (lf 9076680881059448520742) (lf 2483101701)) (node (lf 128104984289445) (lf 6715317487938654404632) (lf 128104984289445) (lf 128104984289445)) (node (lf 1459212463857270853) (lf 1319041) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 115458116829196) (lf 14966972575) (lf 14966972575))) (node (node (lf 42334217707533) (lf 3473729) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 9371927859933582409756) (lf 11879702701) (lf 11879702701)) (node (lf 1486237360290627594) (lf 11945787425) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 136905372803241) (lf 6051225688587089690638) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14295670941) (lf 3482023) (lf 14295670941) (lf 14295670941)) (node (lf 135802505322663) (lf 9371864816135868874792) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089988771796639938) (lf 1157552660737228868) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664461525) (lf 107763145932836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 270365) (lf 918828887084204067) (lf 270365) (lf 270365)) (node (lf 4094009373) (lf 9372062982216054931510) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 9002704737087451774984) (lf 16711884953) (lf 16711884953)) (node (lf 1144052310303523002) (lf 9076599809669085937690) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 9076680887656518287410) (lf 11208302727)) (node (lf 1523884) (lf 6420178592157042720796) (lf 1523884) (lf 1523884)) (node (lf 8412670172895966150788) (lf 1157533965012746248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810593) (lf 6567779557548658819084) (lf 1810593) (lf 1810593))) (node (node (lf 918828892453707908) (lf 3424585) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816619602099) (lf 9371765731446508404766) (lf 102816619602099) (lf 102816619602099)) (node (lf 120960239378572) (lf 16778535034) (lf 120960239378572) (lf 120960239378572)) (node (lf 200119438377004) (lf 9076536752677232869390) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 9150404810258172526636) (lf 8120639513) (lf 8120639513)) (node (lf 14832804051) (lf 1157559260223012968) (lf 14832804051) (lf 14832804051)) (node (lf 1684412239320891446) (lf 115460666966066) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10773132750418740527108) (lf 981886979388424227) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341883) (lf 9298276008120105762874) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 8560036922513145774088) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243728991) (lf 9003056027753991962650) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 9740205152083657170948) (lf 3211559) (lf 9224263857341322543172) (lf 9740205152083657170948)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 891789700690919436) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 7305712370893166362636) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3342675) (lf 113810124955783) (lf 113810124955783)) (node (lf 11363716799950966136882) (lf 8043708244528061857822) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14966972559) (lf 1125984577425514522) (lf 14966972559) (lf 14966972559)) (node (lf 16175145169) (lf 9224173755661961019406) (lf 16175145169) (lf 16175145169))) (node (node (lf 119857371906203) (lf 3473791) (lf 119857371906203) (lf 119857371906203)) (node (lf 34638576115739) (lf 9297996778346138517550) (lf 34638576115739) (lf 34638576115739)) (node (lf 12618104422856315822150) (lf 9002641686692668473352) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440393817) (lf 127557442535506) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 100617059377319) (lf 1080983764853276707) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 8855419052257054507084) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 9224254817156718952456) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 8560090981101837107236) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7379382255801213173892) (lf 3195187) (lf 9224416980828165046342) (lf 7379382255801213173892)) (node (lf 1564847) (lf 9150422815860589019164) (lf 1564847) (lf 1564847)) (node (lf 128107132035269) (lf 1157540562485264398) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 9002956940865608237068) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3228003) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443220149) (lf 8855256902879259574312) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 1157559255793827878) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 9076842997451894620174) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117414157133615939724) (lf 878288799225069596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325083) (lf 9371846809433940754486) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 91268592222216) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 9002749782979330211866) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727112241161) (lf 6862891436130552741904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1548449) (lf 9371927891819419615318) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 6051171644292049518604) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 9076743930354720194596) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 4630814725) (lf 3326223) (lf 8560235097389424853030) (lf 4630814725)) (node (lf 128104984289417) (lf 6715326495137909162008) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459212463857246212) (lf 630578716837249032) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 761945) (lf 137448349712396) (lf 761945) (lf 761945))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686313) (lf 8043537107742221467678) (lf 11879686313) (lf 11879686313)) (node (lf 1679437) (lf 13154656324) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 7305604285601620901902) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 116560313385092) (lf 3277173) (lf 116560313385092) (lf 116560313385092)) (node (lf 1107986675685277862) (lf 8855401018067335692328) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 48933972369477) (lf 1157562556342026308) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618513076) (lf 135250937036836) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1319069) (lf 1080958476085461027) (lf 1319069) (lf 1319069)) (node (lf 12685107373) (lf 9298077849736501100602) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 6567779555349635563528) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615709) (lf 8560172040397571784730) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 9002902918560800620594) (lf 13356032135)) (node (lf 3288702989) (lf 7379409283991684235292) (lf 3288702989) (lf 3288702989)) (node (lf 179225630408775) (lf 1157560353292206088) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 8560027917512914272268) (lf 2105553) (lf 2105553))) (node (node (lf 43433863553039) (lf 3195211) (lf 43433863553039) (lf 43433863553039)) (node (lf 1089973376620331187) (lf 7822257243650597011486) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436465223) (lf 747682209196195866) (lf 5436465223) (lf 5436465223)) (node (lf 16174932143) (lf 7305658328797149446158) (lf 16174932143) (lf 16174932143))) (node (node (lf 32437539397643) (lf 3244411) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 16711622839) (lf 16711622839)) (node (lf 14564368581) (lf 1157560360539963508) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672215) (lf 137450899849266) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 1135017065582231587) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 9150512912042392404040) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 7231925392399170682888) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889002893577273406) (lf 9224470999834437779482) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 92919001325703) (lf 3326247) (lf 9224317900536851087428) (lf 92919001325703)) (node (lf 1360121175547961358) (lf 8043564128240474112028) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 40136939708425) (lf 1157559254048997388) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 9076599801972504543244) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837190414786694) (lf 3424599) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416622771) (lf 9150566932148176764958) (lf 12416622771) (lf 12416622771)) (node (lf 7583965263) (lf 945846087204503585) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 9002893891570336563214) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537051025421) (lf 684626310546522128) (lf 33537051025421) (lf 33537051025421)) (node (lf 11584834534455804051482) (lf 9372026949020989390894) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804653068499) (lf 5682236760618164142088) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 134155988795496) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 819750800968704134) (lf 1144034160575987747) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 516145) (lf 9372026965513663807564) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 9076689871766028861448) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 7748515306650433257508) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7379454317793767399556) (lf 3326259) (lf 9076897078030818508882) (lf 7379454317793767399556)) (node (lf 11745419407) (lf 7600977378459460927516) (lf 11745419407) (lf 11745419407)) (node (lf 128106595131529) (lf 1107974028549603342) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 9224479999337111142412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316510998665) (lf 3178857) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 8043618178033072422952) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 891810587452260385) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 90170288537626) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 52231030431771) (lf 878304192388087836) (lf 52231030431771) (lf 52231030431771)) (node (lf 16845856947) (lf 7896134305132256542774) (lf 16845856947) (lf 16845856947)) (node (lf 8120901705) (lf 115457848393736) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936701104218) (lf 7231871359099246788634) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 89464347790445215167578120) (lf 8043492064049366286352) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 2105529) (lf 9298276023513268551766) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 7305550241306580729868) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 9076897052742051069988) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 141839281766404) (lf 3178761) (lf 8560090982201348735014) (lf 141839281766404)) (node (lf 128104447402149) (lf 8043618164838932889616) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 9298276025712291807322) (lf 1614019) (lf 1614019)) (node (lf 14967070927) (lf 9224011624975863758860) (lf 14967070927) (lf 14967070927))) (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 7583703087) (lf 9371873816738053865500) (lf 7583703087) (lf 7583703087)) (node (lf 8560262142083443769480) (lf 17248239642) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 107761669537806) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674638256168252850312) (lf 3195245) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437260579666835947558) (lf 7527172394363048755240) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 185823237144659) (lf 1044932980890206258) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 115459056353306) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 855771900802187406) (lf 783713199668355102) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4094124085) (lf 9150548930943806783542) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 6051225685288554807304) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 9076545766473557393434) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1155205) (lf 3522833) (lf 9224416963235979001894) (lf 1155205)) (node (lf 8560118005452542083208) (lf 8043618169236979400728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377247941) (lf 9127862280) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 7305604284502109274124) (lf 1827033) (lf 1827033))) (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686353) (lf 8043564129339985739806) (lf 16174686353) (lf 16174686353)) (node (lf 630797) (lf 17248698450) (lf 630797) (lf 630797)) (node (lf 8389533773) (lf 9224065669270903930894) (lf 8389533773) (lf 8389533773))) (node (node (lf 10330573028833030774792) (lf 3309943) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825655833) (lf 9371927866530652176424) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610181) (lf 1157559257941311558) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 115459861659686) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 981891933230809140) (lf 417827) (lf 417827)) (node (lf 16980091061) (lf 8043744288718243676218) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 9002749773083725561864) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245789) (lf 8560181047596826542106) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 40133852209157) (lf 3178789) (lf 9003056040948131495986) (lf 40133852209157)) (node (lf 11879686285) (lf 8043492070646436053020) (lf 11879686285) (lf 11879686285)) (node (lf 127008023060679) (lf 1157509776025010188) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 7231871351402665394188) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365063) (lf 3359055) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 9297996769550045495326) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322848423588720590862) (lf 1157532866709061658) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654084739278) (lf 9224119712466432475150) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622825) (lf 9150666019036560490540) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 6051162634893771505672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372063017957968363702) (lf 135253084520516) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026919682631049348) (lf 1135019264605519907) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819325087) (lf 9372026963314640552008) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 9076599799773481287688) (lf 6241869909) (lf 6241869909)) (node (lf 17114816703) (lf 8560036937906308562980) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 110510650499205) (lf 3391789) (lf 9224471022924181962820) (lf 110510650499205)) (node (lf 97318524477583) (lf 9371765730346996776988) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125765) (lf 738678859104550926) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 9076680866765797359628) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3440993) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170917) (lf 9372080983420424912926) (lf 12148170917) (lf 12148170917)) (node (lf 7583965257) (lf 1125990077601628196) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 9002902898769591320590) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861595) (lf 918813493921341456) (lf 12684861595) (lf 12684861595)) (node (lf 138001394393267) (lf 9371864822732938641460) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108007568621101266) (lf 7748272096877392019464) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905641238745) (lf 137455463252086) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384489) (lf 1144046259834699888) (lf 1384489) (lf 1384489)) (node (lf 1564861) (lf 9372026966613175435342) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 9224317867551502254088) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 7748524313849688014884) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 13020217476) (lf 3244301) (lf 7305793449980110340134) (lf 13020217476)) (node (lf 128105521160359) (lf 9372026932528314974224) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 9372081028500401651824) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 97865930522636) (lf 17114587351) (lf 17114587351))) (node (node (lf 42332338626565) (lf 3375425) (lf 42332338626565) (lf 42332338626565)) (node (lf 3288670225) (lf 8855419025868775440412) (lf 3288670225) (lf 3288670225)) (node (lf 6107537419) (lf 11141390374) (lf 6107537419) (lf 6107537419)) (node (lf 136904835899593) (lf 134149948997646) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295670937) (lf 3285391) (lf 14295670937) (lf 14295670937)) (node (lf 135802102669479) (lf 9371846801737359360040) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605361361107) (lf 1157562555134066738) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205973) (lf 137449289236506) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 999903581619609742) (lf 981877083783626787) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4094074925) (lf 9150666024534118629430) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 7305604282303086018568) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663513274) (lf 7748434236359582302234) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1613957) (lf 3473689) (lf 7748515314347014651954) (lf 1613957)) (node (lf 12483674284) (lf 9372080980121890029592) (lf 12483674284) (lf 12483674284)) (node (lf 7822338331541218279556) (lf 882780298318979080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810649) (lf 9076491715581447454732) (lf 1810649) (lf 1810649))) (node (node (lf 918820095555379332) (lf 3293511) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1378131176279400482) (lf 7896026205547059920926) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 120960239378628) (lf 17248977012) (lf 120960239378628) (lf 120960239378628)) (node (lf 200119438671948) (lf 7748371179367729233934) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 14564139161) (lf 3424633) (lf 14564139161) (lf 14564139161)) (node (lf 8120639541) (lf 9372062974519473537064) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 1157559258746617938) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 137450094542886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10773132750418941878306) (lf 981891933365026870) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4228341815) (lf 9298140900131284402234) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 7231871349203642138632) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606779068) (lf 8560235090792355086362) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 8560181070686570725444) (lf 40134926082057)) (node (lf 97318390243469) (lf 9371657643955939688476) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486430125394151096454) (lf 882794047046451212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 9076545758776975998988) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 3227987) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412517) (lf 8043699237328807100446) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966972615) (lf 1157552657918656538) (lf 14966972615) (lf 14966972615)) (node (lf 139653413453998) (lf 8560090969007209201678) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064487963) (lf 9372080991117006307372) (lf 33539064487963) (lf 33539064487963)) (node (lf 65427317907539) (lf 7305541231908302716936) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372058511608756486326) (lf 134153707094086) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1324083581899038754) (lf 981897981551394894) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 17114325175) (lf 8043708269816829296716) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 8560172030501967134728) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 7231925407792333471780) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261177481) (lf 3457327) (lf 9076743949046417866822) (lf 110512261177481)) (node (lf 11745419407) (lf 7896044218846057807900) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614601) (lf 882783600947789838) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 9002902897670079692812) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072136) (lf 3539297) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702591025317) (lf 9297933724652820332584) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 1157533967026012198) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 9002956941965119864846) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730843) (lf 1135014318145765392) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325107) (lf 7600959378354602573878) (lf 12819325107) (lf 12819325107)) (node (lf 5973401685) (lf 9224011622776840503304) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 7305649328194964455450) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112241189) (lf 6715299469142098378768) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105535) (lf 9372081013107238862932) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 9224479997138087886856) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 9224263839749136498724) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 4630585349) (lf 3211535) (lf 9224254833649393369126) (lf 4630585349)) (node (lf 101716168319113) (lf 6862891440528599253016) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953868503918762827780) (lf 141300398063649) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587295) (lf 127552744914956) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217805837) (lf 3506497) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 9298239962830412316700) (lf 11879702697) (lf 11879702697)) (node (lf 181424653697034) (lf 11946696754) (lf 181424653697034) (lf 181424653697034)) (node (lf 132506789159081) (lf 6125012664882062114830) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 98966516727940) (lf 3506545) (lf 98966516727940) (lf 98966516727940)) (node (lf 855785096552530086) (lf 8855364989270316662824) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1089990970819895490) (lf 1157559257807093828) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664461493) (lf 108862657576996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 270361) (lf 927836086473162787) (lf 270361) (lf 270361)) (node (lf 8389107757) (lf 9372080996614564446262) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 9076491713382424199176) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 9224173762259030786074) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 9224254840246463135794) (lf 13355786375)) (node (lf 1523886) (lf 6641539521041959993372) (lf 1523886) (lf 1523886)) (node (lf 1630279) (lf 1157552656710696968) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 7231862344203410636812) (lf 1777873) (lf 1777873))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 7379535385880762466334) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960037978252) (lf 17249026170) (lf 120960037978252) (lf 120960037978252)) (node (lf 17114734823) (lf 9224110705267177717774) (lf 17114734823) (lf 17114734823))) (node (node (lf 17044376608779) (lf 3539321) (lf 17044376608779) (lf 17044376608779)) (node (lf 12416639157) (lf 9371765739143089799212) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 1157560359734657128) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537855774774) (lf 127555295051826) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 99517413531813) (lf 981891933633462330) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 9372062984415078187066) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 9002758780282980319240) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893577470046) (lf 9076843004048964386842) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 84122371432583) (lf 3227943) (lf 8560235113882099269700) (lf 84122371432583)) (node (lf 11142112670088899641358) (lf 8043555121041219354652) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535120453701) (lf 945844441829752844) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 7748434228663000907788) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697607) (lf 3391829) (lf 113811198697607) (lf 113811198697607)) (node (lf 11363716797751741530148) (lf 8043735266125826129950) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 999913480378695822) (lf 1125984577896005658) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16175145137) (lf 7305793436785970806798) (lf 16175145137) (lf 16175145137))) (node (node (lf 119859250954395) (lf 3506559) (lf 119859250954395) (lf 119859250954395)) (node (lf 67624193450035) (lf 9371783754641110941742) (lf 67624193450035) (lf 67624193450035)) (node (lf 119311441748167) (lf 9076428662987640897544) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 134154512400466) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 96218610196615) (lf 1117012562409111587) (lf 96218610196615) (lf 96218610196615)) (node (lf 9371806279240076607646) (lf 9298140910026889052236) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 7748524298456525225992) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 9076599815166644076580) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7379454313395251101828) (lf 3227955) (lf 9076897071433748742214) (lf 7379454313395251101828)) (node (lf 1433743) (lf 9297996768450533867548) (lf 1433743) (lf 1433743)) (node (lf 114912455598217) (lf 1044923633766301710) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 9076743917160580661260) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059469) (lf 3260771) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154597) (lf 9150404808059149271080) (lf 16443154597) (lf 16443154597)) (node (lf 16174948557) (lf 1157560355305472038) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 9224416950041839468558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 878294296783290396) (lf 1302559) (lf 1302559)) (node (lf 16845889723) (lf 7896125297933001785398) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 97865662087176) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979451) (lf 9076536759274302636058) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727112224777) (lf 8043483056850111528976) (lf 57727112224777) (lf 57727112224777)) (node (lf 2105533) (lf 9150666042126304673878) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 6124958620587021942796) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 9224317882944665042980) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 9463472261) (lf 3408145) (lf 9002956955159259398182) (lf 9463472261)) (node (lf 128105521160329) (lf 6862900447727854010392) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747322053) (lf 1157502079175065608) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 6051225687487578062860) (lf 761937) (lf 761937))) (node (node (lf 95117487743109) (lf 3195205) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 6862963501421172195358) (lf 11879686289) (lf 11879686289)) (node (lf 663629) (lf 17248583748) (lf 663629) (lf 663629)) (node (lf 8855486620552901755048) (lf 7748326143371455447054) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 116560313417860) (lf 3309941) (lf 116560313417860) (lf 116560313417860)) (node (lf 1107989974287311014) (lf 9150548923247225389096) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327403610195) (lf 1157540566243360838) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618382004) (lf 137449960325156) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1319065) (lf 1135001672419213347) (lf 1319065) (lf 1319065)) (node (lf 12685107357) (lf 9371864826031473524794) (lf 12685107357) (lf 12685107357)) (node (lf 6376087635) (lf 7231862342004387381256) (lf 6376087635) (lf 6376087635)) (node (lf 8389615677) (lf 9002893898167406329882) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 891803995215036551) (lf 3359007) (lf 9076689894855773044786) (lf 891803995215036551)) (node (lf 4094009381) (lf 7526983236581629083676) (lf 4094009381) (lf 4094009381)) (node (lf 179226167279687) (lf 1125988426656464904) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 9002749775282748817420) (lf 1712289) (lf 1712289))) (node (node (lf 43433863667727) (lf 3244363) (lf 43433863667727) (lf 43433863667727)) (node (lf 133053122248883) (lf 7896044219945569435678) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436465167) (lf 1157516374034399258) (lf 5436465167) (lf 5436465167)) (node (lf 17114652879) (lf 7748380186566983991310) (lf 17114652879) (lf 17114652879))) (node (node (lf 50029725442059) (lf 3277179) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416622761) (lf 9298077842039919706156) (lf 12416622761) (lf 12416622761)) (node (lf 16443449557) (lf 1157562559697469558) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672183) (lf 108864805060676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 810742502202318980) (lf 927853678659469347) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8523341871) (lf 8855401035659521736776) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051418) (lf 7305712368694143107080) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 14093889002893308837950) (lf 9224480007033692536858) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 110511187370119) (lf 3424553) (lf 9003056050843736145988) (lf 110511187370119)) (node (lf 1360121175480778766) (lf 6862999529118679597084) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 57729259986953) (lf 1157562552583929868) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099005867796758692) (lf 9224173754562449391628) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 927837191354318991) (lf 3539287) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702591025331) (lf 9298140884738121613342) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465169) (lf 945846090358997028) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 9076680867865308987406) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478164998020239958042) (lf 711647908310794256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11585104751533025091634) (lf 9372080992216517935150) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804116164807) (lf 6051171642093026263048) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 135255500439656) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035927981531660455) (lf 1144034165206794330) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1056831) (lf 9298276018015710412876) (lf 1056831) (lf 1056831)) (node (lf 16980353243) (lf 9224263824355973709832) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 8560172045895129923620) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 9224480049914646020200) (lf 1006739467)) (node (lf 1450033) (lf 8043699236229295472668) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 1157560353694859278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098088) (lf 84671925010446) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 114908697043081) (lf 3211625) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508519) (lf 8855274917277769089064) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 891810591411847218) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768820) (lf 91269800181786) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10551960982613844549658) (lf 918820090991108124) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 138001260109979) (lf 8855364996966898057270) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 127552476479496) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701104186) (lf 7305658335394219212826) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 89464347826477860678565896) (lf 8043564121643404345360) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1450145) (lf 9372081014206750490710) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 7748272099076415275020) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 9224471005331995918372) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p39166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ca8e9c2f70e394746321889d239f24e447851cd87ee0fbc3f68382a19b1bac86651cb8dda0dfc16151c9810e125a855c65b0dc642aa8e3c00711a2243c3f751c58cd21b1a8e1c66b08a5201e49c880683a7439c0e950cd8fba1f6c3c685b70fd9217642e90cd087d470614e81b704410ca62b987d706520edc39683e50eb6463444944538812114a8d5c4f5235546fe8c58162a37b0fbc315818ca37708b405851b98dd20c5a8dbc6550869461e31191870a5546d631187bb22fe238a8d4c19d235146ce2058564a35317848d451b190fe0b628cbc19d073e0f0c202518f879607548cb918ea35f19740e251ad8cae07128d5c41f090146a63038640a333101c30391a123311b6e3f084fb0db5469e0eb8220989f313c6288404a34b18ac3168404a3471f8436d51a18bb6177421a519f91220f928ccc4ef233219028cec407086546068c083e4a33706dc115519988ce135a3a6c409088a003a3a4c7490c961d328cbc31f232b1ba416051938c9e003a8c8c80311dd463e0ea8316a31b1ff4497518b8c4620ec4a288e490cf25144335179875e45e28c4c19d0bd602ac0ba518791ca25364a288d691d720044758622900b188c4718805129a44ba8c2c62709ad460e222803ea303223c8bfc94f12993fde2d28ff6a2f30e1c19282ab07ca45e4168517d845200f4243517b87ca45e643f8945112145de2c8876ea2eb0f0c1e2914f807a453a41ac923106945ce01e8480a2e31954219516f8af214aa1b9c37306221bb4161516d836e094a8b5c6990ee131266258c49080933a61e1823699cf339c6748404a2d3067c8a08639080922064988880a2cf1b9432851658dbe19428b1c1b722c30e8c17c515f8cce19428aec3a3053a10128adc65d095d061e0cd8186a2b3162c27a9157883e12228aac5e90f61454e01e800ea2a30bb410181c4a24f101c893514f8ce607928a6c2e70581452e2c79140a2930b9c08b51478cda077a8a2c6ed0ca1450e0cf8593026545060cf8132a27f130c826513d83360f1c0c3513b807e003a89cd103119d22ae40c88aaa26f19a43284857818a215c40cc923103144d617382bea2671f04334874e910f253c443513186fa08da226c40908991efe3e985ff0f7d44be3e987bea25b1f542ec83e502c62244895c945107544a63ec86d307ca244c48a8894a237446c45d51278a72145a892c9231279448e20384690899448612580aca23f196c328511d8dd2194246dc94f11b5231e4a788c6920b24e4482511b8fca241435a5119a1ce073a88bc8f30c852d7e334874a96bb1f843ee87db16be2d743538b58a22b169c8844b0188020fdc018802b04a52bfe31e8403080202940824afb8fc21f7c5808afb0cee2bfa3f6c7dd0fb643d43f6510da22a10f2457c8e1115d1fae3f58006a1c343044294bf78fc21f7c5fb47f5800e1fce3fa87f28ff31fe442e50d990ba1104866c7f911611fb60e487ed0dca19a486c47ed8fc21f743ed87ed0c8a191c364878f04aa0d3487090cd1935205e49d8816a1c31fb468687dd0fb6191c3c7834d0fc21914364825521c11fb63f087dd0fb6326c3f686c70d9a192c12a878f069a438687088be99cb079c0fa81ef187a339401181c2a1af130c85448bf834a435c0e947ed993606943f087dd0fb612ec88687910f1a0d3432586df0dd61b2412a822d04ee43346988cd318fe34f404285a5093622fc3f687eb10ee001c15890bd00220b140e38ce4a19b069418190cd218d445645788e110b544362cb84bb193607241f783fd06321f743ed863d0c6618ac2dd840b0dd61e3c1a686510cd6198426b910d1a52332c04490c710ee1fb445f849aa21b18cc31585bb221a321a888c025001d44362cb910d1a6e0224888843d222722a43f488bd09354446205845b08be346461e910f804a4252886c1a5218e0c0c43a87e910aa22a40e8843d1956442e3f087df0cf619f45c74bf78cf619f45fb51098aa2441e220850b220b22a449d88cca207248c45f5101810243fe20e90fd913a1f943f1c7e3000d43ee12581c6a1f300740da50c7834a431a662c5a5198943de3f890c490a31fe442850f58dda43ce1be878ea1e3426c4655097800e425c0da50e58606154487248d391c2234a877c6430a1223dc876c90f11a143ae01681c6a1d311a434d50e78c86215449d88f2a1cb142c15990e391a6238443d50e1860632ca86fc1ef03a143760d28303216f190c85b82b2a1b700ac00750d98fbe1f6c1fe83ef062e1d1a86bc8550fd221d415950d5805a047a869c6450fc21f7c31e86390cca120435250d180ba04ca867c02d001d43360e990cba11221d2864c2af10ea1fa442a81d0a18f0c0c15950c591ee190a861c873218324e442350bfa17a42dc32150bd859e0ac2406c939101942ee0178539023d422e84588bea1730ac485bc8f7216b243c43c50b3805a094a858c499000e22fc49187eaa15f016c08350ad81e600cc06e50ab8fbe1f74174871ca153428424d48c391c2230a853c4a1093142968508498a14700ec00750a1a11e22fa84fd0911179427645d909b9272227284cc7df0fb6157c3a25097908e24e43f150958066003a849c8f3212324ec454508f8fda23d647a8642a11b1aac3568c02a117248c47a508992762152843c7e10fb6421613886c8a10706940e942ad834e0ab2840c1a7055d) (q (ReplayFast.packedGroup 6 0x299c37a87990c8623c447b87e50fe2227420a8a2519da33dc29c82af19e128963ee87db0606289469f4a678fba1f6c67587991a1e28963c783810fd921562b987e10cae1f7c34e87db144a0b4c5b3885505ce342a512c7db05a60bdc5b348d1836e21e63548b408fd3195c3f087df0cce081c34e42d38fbe1f6c3ee82c50ae6195c4e487e117ba18f4201840107fa0fbc16990ab0e3a192c36e86e10d3a1a6c10d820702120c64505806903320a4c3218455058a1f743ef871f0a361f6c3f08bdd17c61aa45a0839317c218e431588f111ee1f943f8889d11a210543f482ab173e08b45ae832917a6141c2b184691a251fa628d8d0d14ce3412169c7db0fba2f8c3ef8be1065e0e4c37b82c50ae6195c0d489c90fa221e4169887f0ff624b43ae857d177200b432181c50d0e1fa243cc5730fbe1f6c5f087dd17c61bdc4e488550fd2190a42ac2a907fa0fbc333866319ea34f418c830300d11fa647987e91152215447887e5113a1f7c3ed8be10fba2f8c37b8c1918ba0e4c2b9865713921f845ee863d0806100434e869b03ce086c1038455021230ec67a8a0b0026073c0e8829308320ca468b843f08d2349a2b9c7df0fb62f843ee8be30fc22f743548b410ae6196c0de8d350dee2d9a2b9c7db0fba2f8c4e487df17c215cc69a86f70f321bd469d8a250dd61bb43728d2d1a1234dc87b82af90f223441578a678e5a141a512c7dd0fb61e3c1a6837d0c8642e468445738fba1f7c2b991d2919723c432145738de61f6c3ee8be318b606a43ef8be10dbe1b8469d82f70f3e2d9c38f85450a360cbc69687d11a2a006c20e82d9113a21fc3f287fb119624b428385730eb9281604189b38c86422c24b49139076251441549118ffe244a352c039020d1a8e35286450d451c9661a8c3308b630da38fc7250c8e1c7a45cc031116f0094115486588020ff411182290ffb008c84a40698fb61f845c887dd172e2cdc3ed87e117221f745cb806923bd02a68f0891080d31f6c3ef8b950152289419a819700d22dd42be87e1172226cc3fe80a5140a0a4c8f191dc8ffb26cc3ed87df172a1f745cb87fd0dee2d8c0548a25066a1f845c8806916ea19dc2be84e70c7a18cc20083f70972094c20681a9036e118c57c88b9052207fc40188648ffb1f6c3ef8b950152289419a87e1172201a45ba86770afa139c3ee8b970fa218f4319875d0d4e24cc5bd87ff116e26cc23187fd081a12e24d9c7db015228940348b750082012c8eb8a04815302a43ed87e117221f7c5ca806916ea19dc2be87dd172e1f4420083f7170626cc087810d16c6299c1c9832f0eba2ad449682530ff606a48d849b381521f6c3ef8b950fba26cc5cb4b838fb61f845c887dd166e2e5a4d9c6f713652cde3548b368ffb022c3ed87e117221f7c5ca806916ea19dc2be84e70fa20cd43ae892f0ffa2ad40cb882114ce0284502829301e12ad604587db0fc22e443ef8b9500d22dd433b857d0fba2e5c55a86a7140a02945bd49b3821e2d8a054c7db0fc22e443ef8b9500d22dd433b87dd172e26cc5c186f5015200bc21991710cb234d2054c7dd0fb62e5c3ef8b9517061f845c8806916ea19dc4d9863d0c7218cc1fe86a716f612e404586a9166e029405480ab140a299c8de8333066a2be4512800f23df01748a051ed80ba003a8f4c7e10fbe1f74329871b23cb192c34d51538cb22e2e017843480d31f6c3f08b910fba2e5c8ef87db0fc22e445c58af900d201043ee8b970c720ff43548b3723ae281402491e8971701a402087db0fbe2e543f08b910fba2e5c4d9863d0c7218cc1fe86a923ca2cdc8eb8a0523da12e42448481011602a4055867514ce2e2c55a86f716c6454c8e04b8b8fb61f7c5ca89b30ae62e2c224800e956b1f743ed8b97073217643f08b9109d60a4c0cc87df172a1f442018ab4a37b1f743ed8b97073217643f08b9109d60a4c0cc87df172a1f4420186f50af22ad63ae892d125e1fec3fe883b1042239c0b080ed0c4604d40bd80b7237a2ad28f6c7db0fba2e5c8f287df172a1f44206841f17061bd42bc85d123da19d43ae892d0ff6235c29551ed80d2010431e863908020ff42438229007a19cc40fc27103c901a63ed87df172a1f845c887dd172e18f431c840107fa207c33a867915f201a4244822b0d521a9c32e8b3716f606dc20f8b630e4a1bdc61d40698fb61f845c887df172a207c33c8af900d201844d9800ea3d703c48f1c82123c31ff44168128903f1f6c3f08b910fba2e5c31e86330d521a9c59b8b7b23ca478c8f084b9011602940558a0514ce066414985d90732477440f87fb1076058a8f2c7db0fbe2e5431c83fd066a47948f4d1411449478e3ed87df172a2e0c2bc87dd172e1bd43f08b910d4e2dec3548b370fa210041fb875d125e1ff441091e3186e475c61d8a050ca60a4c392871b23ba192c12981b70d39478e3ed87df172a2e0c2bc87dd172e1bd43e8875d12661ffc430892f0ffa20843f08b910d4e2dec3548b370c7a18cc20083f723c6477425c8253084211f40d48d3503fe1c940db8af8a3bb022c0528a05033247728f3d09b114d4796199833515f201c451251e385220a4c57c806f140947863ed87e117221f745cb841f23bf1a9c5bd51dd89d603c28edc037001d47664a28942a3af18f42018401014a04228eac84f1147238445148339006) (ReplayFast.packedGroup 6 0x317c2df8bd299b71f6c3f0863d0802100c0558109141e01b43fd883b0fba303c1cc85d90c662ee40498c45897221e25dcc19502c501b63ed87e1032a1f7c606882b00da28b42c08335024901b63ed87e119b62dac49689e70fbe303420083fd07ee0fbc8b48bb90042043c6578bed05ee15e4036833323da2caa036c3fd177202ac622840107de0fdc8b487db0fbe1f8460687d10eba01b4507809104a62d2a036c06b00da2c3a5fdcbfb0e5a01a266dc7dd0fb61f8460787df181a1bdc16280ab0c7a18cc657871f1122327e2a284b8986b065c2ec87f09867333c3a98cd290c324544304c19804e092c0e14913832e244a2e8c7dd0fb61f8460785d90ba22a6408a8bec97ff1f7c3ee85370dc21c6a5f3c9311059034631e84030802034408340ab81561f6c3f089e717a3009c007489391260f925cfc6550d352be63f087db0cd61b22572c01f001d2ad6125823290031f843ef87db08020ff4330869b0cae469c364461f8fc217563ed86c689cb00243f087db0fbe18ac201840107fa0fbc01d803d031e08a41108ae50cca195c34d874d15f22f9a1f0c0090fc21f6c315840307de1d3401d8be71842063c05d8ae481571f6c3ef87e1181a2e7c51683350b02022c3ee8c0f13ce0ff41fb80ab07c20e641c9839715322dac5a58165022a462405082af141e13945408041009601245e38b2b113a47040db8b750d2200f455a40ab8fb61f7c3f08c0d173e28b419a858101161f7460787d117a2187c2ec85d10baa2a645f682af022a02ac0518b6b1696283c37b828b10021d7433a8a81009601245e3889d16552a060cb91ea9003065c49a880115012f765f6811516d52f463ed87df0fc230345cf8a2d066a16040cb808b0fba303c3e886330c5604945e8882b0de61fec41d89430fe21e9454c877302ca16fc6438bd38b5230125e8c7db0fbe1f846068b9f145a0cd42c0819701161f746078caf024a1bd437b882b17da2dac3fd811510761fc454c4bb98fba1f6c3f08c0f0fbe303437a86f717da043c5b54883929e220a5cfc40107fa0fdc1f79169003e1f843ed89e70fbe3034007805d00be1a8c5878caa972b462c0b04b91866a1d640948935170723b441847f18732058a392c7f10e4a344422f8d14968320040cb883102512c3e3f087db161e19dc5a04b0f8fc21f6c5878bc696f720fc4714823905a24c447347ff8ffe208a41fc94f107d2dd601791b6922704a44898162924324ec4904b6786b642da5b1c1a3034e336a3f7c7ef000d2d76010800e969f06948644891912228a62038a288fe31c9423087f091232d3c64f42d38fc21f743ed82d31122303a5acc40107ee094c16988f0969f12841574b418cfa2caa59bc65b03892c562508d18961f19e4587410d8fbe1f74086810b0e3d2be605d8c6495a71f743ed87df18221f84607863d0c7212245e68677009630da4e5c7df0fba1f6c608872d17fd23c63ee87db0fc2303c20083f704a622463558b4e85a71f843ed82d28fe3117469046a58fc21f7c35187db181a28b45958bc70cfa013c61b42d38d4e1ab45a542af8fc21f7c3ee87db13960abc3f888f110f222443298a29001e0b4c351869d0c96434c38e871b00b6045405742d38c7a18e420083fd0d4a02bc169806122e60882169c6530fc21f7c3ee91e90d3604541694ab58fc21f7c31e863908020ff411084810cce1a6a514c54522a5282e1c1823691231f6c47889cb0fbe2f84007889106662be458a48918fc21f6c5ee87dd17c61aa45a08879112202845058199156a0aa43f886750fbe2f843e88b5d17a215e437a8b370eba2d9c49a810b100228a4540c8310249224647882af0fb61f845ee87dd17c6272c007887901161fc43ef8be10fa218f42018401150202bc0ca85d90732058c41d86a50ff62c5435188910522016c08380c9018e2d6456983bd06660f925aec7f10cea1f7c3ed8be10fba2f8c3e8810d022a28a45b38581166d1a9631e840308020ff402c86a504412cde37b839305aa1d7443f894512592be63ef87db17c218e41fe833523de28a255ac7df0fb62f843ee8be3055e0ff41fb82f916ce1bdc6574a6788fa10c2512c41d23aa06ca4e4c26f03c1209e401882690f3100415787db0fba2f8c3f08bdd07ee21e2478c2af0fb61f745f187e117ba10041fb802710f3094c43c47f18fbe1f6c5f087e117ba1fc458a867919551fc63ef87db17c21f845ee87f1055e10041fe822b11e22ee447bc677195523c61fb8401055e094c3ed808b00821f7c5f087e117ba01bc0388a0b1452066414984eb01e21604468c33523c50abe3ed87dd17c61f845ee82af10f115ce8498642855f092c15742d38c961c72157c1a90fbe1f6c5f087e117ba0abc33b867917722c541698a0b0ae606643f881b716ce1f7c3ed8be1065e1f745f183930fc22f7433c8b150cee2ee416c887f0ff620ac468804100e228a42c0812891a319d431e863908020ff424382290ce6421a44ec63d0c7210041fe806122f9215601e82288fe31f6c3f08bdd0fba21e45f147e58cb60bdc87545738fb61f7c5f087e117ba0abc33c8b150fba2f8c37b88d116cd0b4e31e8403080201bc08442af8fb61f745f187e117ba0b4c5b388d10ae61fa43ed82d316ce195c4e487df17c21f745f187e10d461a7422a864b0cc6215437a8bd107fa0fbc173831900d2))) (q (ReplayFast.packedGroup 6 0x9bc0f280d90636062c1bd8253045d0b4e3ed87dd0c7a100420187250212284426e806d09d60a4c0cc805b016e18e4319882101de012c0248bcd166212e42408be305a600ec5ac81b911391c963ee87db13da009c007802709ba016c3ee87db0fc21f7c31e86390c5610041fe803b007212045e687250d46088432b824b0d36071c33182e70ad6283a26ec02f0fba1f6c4f684dd001d138e42e81d089bb100c1fe805b0c7200cc099803909ba2b9c32a87e10fbe18ac20083ef09c61fec18f86630dd21a7451682210aca0b9c29c811c8ff71f6c3ee84dd15ce1f7c5cb87fb0fbe1f6c31c862b0aca15ac37786630e8d138e3ed87dd08060ff402d8639006604cc517803909ba19d43ef8c1107de0c5c5cb8581066a065c3e881251936324c418830311da24d43ad44dd80b602dc3ee87db0fbe3044036863d0c722c142718bef0af232ac33b8679179a2cc4243806f00e2010426e8a11145e066427588d101dd138e6558b0500b602dc3ee87db0fbe3044036863d0c7219dc33c8bcd1662121c20f806f008213740388be3142228bc2718b6b83320cd42c091e301dd2d2e25a842e960b016c01d8b04965709bc11b4b058fba1f6c4f6887895cf1f843ef8ae18cca2b262348b9e91e319bc4784a998dde1942489c33303fd23c637390989003198434e405b80b61f6c3ee880080b7016c017802d0c7a1f743ed8633097223c45f1405b80b61f743ed89ed17a1200602d8800913b1f743ed880193da003a30fc5d31225137603687dd0fb60a441498b3100de2842054c9ed16b9016e3ee87db0fbe304403684dd179a19dc65587dd0fb618ac1f784030c3e063c5738193008201b43ef8c1109ba2f3433b84e70fc21f4402d86a3142201741498a2f0da61f743ed87df18220cd42be80a88c3f01b43ee87db0fbe304426e8bcd0cee100c31e863908020ff40838a11026628bc0258c370fc21f7c40086a289bb18f431584dd088a135a26ec7dd0fb62fa426e8a791422100c31c862b07fa0fbc099818f145e2b9c05d8c2100922cc444e86870c3d137603684dd0fb61f7453c8a11052606643ef8c110fa2100c31583ef008201840c78b3115ce19e405d86d301de2a5648b882591da209253cc4030c7a1004857405b8fc21f7c201863d0802041c02d80590d45293e14984eb01d928b63ef87db0cc61d12507c7dd0fb60ff41f7831b141d1fee3a487fa941f1fec5cb49e78dba194c4e5c6630ca124b6343865091af1f843ef863d0c56135c33084450d352246204802508d610c2422c65917fd20f6476883c90071b7432847fb939632ca352c6590ca104460888a9514f20514527411182222b2409d8bb08ba3107c25c44e590062112219c46b00ed0f8603687df0fb62edc33c8b048223050409c8ae0821b19ac36340ab99e634dc1818d0880db1f843ed89e7015600848ed87db0fc202ac01089e7001e1f6c3ef87e1181a01b454c8b6b169604345168197015601043e8858117221c9c31c862b07fa0fbc01a831f0ad62fea055cb4b112202ac31987dd0fbe18f40888c9f0e3d04463ed87e100da2a64088810d13ce10cc00787db0fc228b431e8401080602ac0848a0f09ca2cac352804907c110ce3f087db015618cc0368a99022a2fb42e881110fbe30340868a2d066a16044488b6b13ce1f4431e86390972103432c852b0866235c24387fb0cea24b43ae41118fbe1f7408881130e3d2d2e5b58cae91231f6c3f0863d0802100c0558109141e2dac31c83fd112230ec5a58b2b009245045164b6b8fb61f840368a990fba303c3ef8c0d0dea1bdc5ee4b4b8fb61f8405582d30fba303c3ef8c0d16962dac37b8891195d0b4e16982ae969710041fb916c9287129c6234879805e003a41dc3fd07de0c5c338831a85b30ad41c1406d80da1fec41d8c4d0fb61f8405583f708020b641298b4b0482322a16cc2d900da1fec46b87dd0fb61f8460785d901561f7c606863d0c6621e425c840d083e2fb437a916e90f31f6c3f087dd181e21e416c806d0ff60abc011883b0bb206544f387f10126283c02d800e85b321e4011806d0ff6235c3ee87db0fc2303c2ec80ab13ce1f7c606863d0c662f1c2be82d917da1bd443f84b9055e103c295487f8cba10ca16cc879004606a403687fb10fe20ec3ee87db0fc2303c1cc85d9032a02ac4f387df181a18f420184010fe20b645b58943141e04140198bd3040a086c4324bd3821e01e24a1c7e10fb6038c048894316950b6637b832f05b1250e01181b7021e01f243cc06d0ff620ec3ee87db0fc2303c2ec819501561f7c606863d080610040848a0f188a2fb44a186f716d61fc40488b4b036e21e408786a490f302ac3ed87e10c7a10042018109141e1f7460785d9032a01b43fd883b0fe2024c43c8c4517da18e45e9915692871f843ed806d0ff631145f6894310761f7460783990bb21f443d287730fb61f8431e8401080602ac0848a0f0fba303c1cc85d9032a18cc31587f102be024c09a88790972151429c85bd1a5e169c6024c458fb61f8431e8401080602ac0848a0f11ae20ec3ee8c0f0bb206543ef8c0d0c661bd42bc87f10a56024c2068c44989b1f6c3f087dd181e0e645dcc5d917712f4e3f487db0fc218f4200840301560424507806d0ff620ec3ee8c0f073217640ca86330c56336c20f82af0126058462681350fda) (q (ReplayFast.packedGroup 6 0x1aba501c40b0ca123de03087e10fb618f431586c70d9209dc26b481d834e2072432d09110e9215e42b9082907704540ab481d859e06ba40dc88d10391b0e470881a83a72c2458740698fba1f6c87a40618cd619b436181d310ca19343ef86390c5610041fe83ef0cc219a411182290632008c559883b00c2003c57a856b00b201a450188f70e52130c69448f7955e02ec500483b90ca02dc41d40618802074c1fe82230452008c1f786c3063219343f087df001e2bd40308b8116fe23dc5b74ab390ca02dc31e862b09ad29e601b8b7a8d87074c325840107fa0fbc330866d0cd2088c18f91348ac7044c00741d38cda074a201c0352221074e4328b2f0d86198433581d319de33cc559866903a633dc2b18661080633ca2b1cb311615074e4328b2f0cd619a433086c304aa158c69b8d2903a629e4559c4c315fd29e6694886508aa2bd42618b0483a72cbc33485630cc234dc0d282550c9629e411682c305f6074a53cc1a50c8a339488c456390ca0fbc597866b0cd2198436182550fbe0ff42b1831914f234845cb80ab09862ccc5b94a7990ca0fbc597866907fa158c18c866b0d86100c57f8af10606130c680440390ca02dc1f78b2f0cd20ff418c866b0cc21b0c32687df080618f431c862b08fe121c012800f0ad62bd40c78a7915e601a43948b8114072acc05d8a02961719a432583fd07de2c2c5a8456387de19a432583fd0ac62c2e1bd8a66959b1d4c39a45638ac643345a84a09959a02ec5044aff8fc22bfc585867d0cf22eea585c7e10fbe2f9433d8bbc96132c245854b518ac619ac334864d0c9618e4319862b0ad616fc28c4b338e522e02597c66b17892c862208735115a24964878924963f068c87c493f921e24fa584c72f15e120ee201862b07de063a2b1c66b0cda158c58f883a95ff1f843ef8b0895e71f843ef8af28ac72c8458f83ef07fa0c6431c862b0ac6219405b840315ea063c5978865016e1f843ee8b51170a2e2455786c316fa02ec5008b33046a2bfc3538b7696672d443ee8b890fc22e1411686a916652c8643280b70fc21f6c31e862b04aa2f02586c7df16192c7e3348b1e961b2c84591867716192c7e58f8cb296330dec1614b0b8fbe2c645854b1f97962cc431c862b0ac60ff41f7831f163d2cc632587dd0fb643ca58fcb31163e1f843ee837b045a2f1c5998b850d522e225e3c62b0c6616f43ed8cb7178e2f0c5fa4bcb8fc21f6c36684bb046e0dec8988cb71946329c88a8c86978f18ac31985bd0fbe32dc3958bc317e52c7e32582c296331f7c58c8bf7163d2f163158865016e1f843ed863d1783135c36648658cda2192159c1a7056522a649d88a908792c2e58c8bc10cf22c2a423c1b50c86473c4234a2583462892432c66b10c92f0e2d185a919992c9e3ef87db00da302433c8b2691e71f843ee806d18061ddc5d5486591e621925dfcaf515e123ce3ed864b0fba1e3c1c087ed192521964328c650cd223ca5dbc03103852ec604f825296e743648414b05a21a420a479c27716e608dc1bd87e10fb61b3425d88f31a5633bc68f8ccb034a169c04490a891e72ec458288f319ee33c488a8cbe976334fc6998cd90b4a44225b9c64d0c962dcc28c86330c5609dc11b837b0b7d23ce22088a9127623cc0d28642973f02242d4849a927b423c49e48658cd221925cec1a7216d2c863f087df1786300433e8b2090771f7c3ed86390c5620ea5c3c1a503a52d9e0d38b6696e718ac31c856a8fe7190c00387f311f12196632866110c92cbe6518b05965e32ca432c3ef07fa0c643268865160a2bd45788caa96e3095445f483b907615943a44b3199462cbe2a88ca696331f8458c4af595ea324a58ec7e10fbe1f745984b19963a2fdc5df4b0f8fbe1f6c0368b0f165e19ec5e54af78882001c454893b0fcd2bc63f087df15e2442c5b8867916e52bd6659830319352bc63f087df15ea2bdc33b8af0962f439c0e84af3970a2bcc33c8b8696132c5c58c867716112cbe3ef87db161e2cba5cbc3fd07de0c640558068963f19dc58f4b918606074a47dc8fb0c852dee011800e96b31f843ef87dd0d5a1aac598cc0b165219f45e24b058c9a18f431c847f221e121a569c77b0ef2016a533c31f058528be3ee82af173a1dd45cd4a2d8942331a508c9430b52283e2538c5e93ff069488c49ed8e2a27f405f89fe8e2b02ec05e8aa680fb2f5c5ea86a9167501ee03e800900f504a60ca833102511c1638287150ca124be14f810491a304ac08e448589fe0a9c0834483890618dc242489d875a1eba418c4ed09ad20b627a85dd0c811b4e3ec86d2904713f408248218fba0d0c386876c8ff71ba428c4725804a195453345d78c4a18a425a44dd8c462dec0c042d3805a46b20b1c1990126175c0b141338dc2102c29d851681530cd42c086231046049202dc05b026600cc3ee87db015104ce3ed87dd0c7a10042018725021228440cc87df182218e41fe8133145e0cd42c082d3126220b426e8bcd009604a226ec7db0fba100c1fe8639026628bc1698931105a18f42008725021228443ef8c110b020cd40cc84dd1662012409444dd8fb61f7431e840108061c940848a1109ba0ff431c8133145e2b4c240866500b600ec3ef8c110fa2160419a867505a624c4497875b0e4e27b4867803b0c7a100420181090c560ff41fb83ef0442) (ReplayFast.packedGroup 6 0xbbe1778b36a423146c907c5970a11483627c892ea417141c22a854908a1482601e803b1d51481e2a48440a40b005c6cd52038cca113a900c03d00763afa8a9c47d22a547fe250841ca3fb1fac87e9103181147ee37585170a2a155c8db51f98992455a8fbc7950f1a0e843d851f583aa1a8a8f9c3a70f6147c619e876ca3df1324236844ea37b1bac28b8515085e16c48de51ed8dd614525fdc4c317f547ae0128321893a10ba18ec32107d20c725fdcbfb087947a61a690c6a3c7095484151e183ea07428efc65508d210c28eec5350a2d475e37585390a2a145c217855708ca46da604c4551811474e1818e84a39f165c2a491a6a38314e45e651bf868e1db28dec5850ad546de2d585b10c8146c648288caa35b430467251ab8a6e14528d3c6eb0a31322e07a80ac86db05940138b8902aa046408f836d06f2066c64550fda1fa10628d0c4c3232322bc220518f858a42028c5c0170fd5462628d8b8aa2fb126c8bbd1390a1145ce457843ea2e31ecc39b516f8cce09a410581e0a2db1b7c3298650a2d711f45e65169886a146c2845163807a441284ed09d08314576012846b2339455e232844ea2ab1994234844e99cb07b46725153804a2f328a8c4ed086144163329104a26b00543fa512d80763a1a890c84307c9447e2cb849aa22b115488a5119924a247288ac51b1799444637690dea21700bc218510588d2114287cc8d30a0e1fd4208843e8ae715cc21f50f7893a43d628d8434a1e712844d950e7a3a23432872c5870ed9437e20386550ca1435e00e80151b5d434e1679080a1a3115428d919ca19b07b44ff50c98e6a19f40e850bd858a071a85cc45b087d42de39a87310fa60eec61087bca15f117c21f50ab88c2363a84fc205037d30166028642a133130c24b9093a13e1102847c43f211744142835087802e1fd269fc87b210134de1b382c09a670ce418d4d2786da349a696c6df0f2a1e4c3e387a9080934ae1778203166d2ffe32e8bfe9a5313e40834d2786f21012690c5950239347e17981c69a33080c18d4d138cda09a410081e090e723a443944ad895a10d2688c2c5037d343e1e6818e9a1b128400b84189a13039404d4d0188ba10fa678cd73002e3c52677c4f119dd3026604844e99df0a948d14ced83ee339600a81b099b7152425d8452999b115420c4ccb87561ec2663c4bb089d32be12a8ca78da21b2a651c0e500261fac407809a993f0b3c64dd081218606d2645c3410809321e45088f90d69319600c81b08d4b101c36f86a4989b248439a4c45881230ee3358bf2984323ac4ab4c118f2e1b443574c0f82ca02d2606c65d006210d2604c4bb092d3016469850697ff00c40e34bfb892e115424e843097ef44e424c4bf58df60ac25f9c6df223d2fbe235803700e92d2e2538496928b1b44359493b90fa231249cc5a50a1524c6261844092472444472491d8e6e142c3d985970f29211e0d18846923706548df4915880e2d2a054c1970151243e19c918e9213065489648ff834a439230fc57b0c3d04a62bd812891db0d1486848d180422342219c02508651fc60ca87f091c30cfc8ae48c98fbe45aa3aec7d70eb91d6e3eb875a82c306540b0415f832a057a3ddc7d30f751ef63e987bc8f6f1f4c3db47b98fa61ee23acc7d70eb106c60d181b0836b068c0da41b3834606ca0d7c1a3035d03c60cc80f081db06640764123832e048a092c1970249049e0cb81268f4b1f543d2488d91da2322421c8ed1085001e446800690fb223443e4839911a20e2409c88d1025202e446880a90232384408480991c22022437c91510dd237649888dc916b24c445a488592622212444c945111123f6487891c906f243c41b48f992462422407c923101d23be49d88fe91d324e448d48e7927223f2321c8f90c85188e477862291cb23a431148e391ce188a44bc8e50c452256471862287cb225c1f247f7912a0f92003c7f7000d1f9e3f380068bab1f8403085d497db101c86d417f832605fa077c19901dd2fa60d390bc8563069c15841d1834a07420e6c1a50399073e0d281ce8303064c0c048318c0e20c25f2c7df22ed22763ee889c925f068449748238342208a3fdc40b0ff521fe018887e949f06645274b8b880e2e2a5bac40716e92f8e20391a097bb162c8d54bd5867e47025e9c02922412f36203917097971f748aa4bc7867e458a5e2c02d22a104260d081088207068408141078342041a218c407086104160d0810482eb06740ba418f8336063a0c5c19b031510be203842e886b101c21a451588161452289c40b0a2510b6203842c88a31024228444f8812113a28bc40b0a2d146620585188f631f743d847718fbe1dc23b7c7df0edd1db63ef876c8ed71f7c3b54189833606220c6c19b03191f3e3ed87ce8f5f1f743d747ad8fba1eb23d5c7dd0f5512160d084848e4b101c3924af995f223da5e0c3a923112ef6336908690bf24c442f4bbb8f2e1e4a5cbc6d109761b2a44cc3e50c46464444c4b8982ca055a447c88f07c9226e1f2889b11312e1607980b09703069486f4b2f8aa22cba5bfc08916fb12848524b7b810e435a5bbc255046d253e370865090d3253c4344b6f80662d725a8d0911091138e0d284e296670d3411c823496630dec11b4b2f8b46441a585c025090d2c26137803903c92bce1c08236956742248414aaf8f32)))) (q (q (ReplayFast.packedGroup 6 0x158e030840107fa1ac2287c67d0cee115433a850f093a1ab42b1857d82c21c2447b84090af91c262508d1c8afb018425086510dbe1b9468b87531629143e0b084550a1e15f485281a5177a33ea2bec061000a021c3218c83118623dc01d8cc70925143e33b867d08aa19d403087e10c7a18cc20083fd0a1e42948628643010e43b44618493097615f425788f716221ac6227803710a915f6030857d0a36142429c87288a1f19d43f0863d0c66069c00289c51326126425788b71182146c876850900d214e4682416188aa1dcc384806d0d621dd43cc81610a1e19f4422472998ea23dc01d844e8afb18f4319919d085a00ac25a450f8fc21f7c31e86330c5630045ec85b9096a12bc01585392339058635887990e1201b43ba877308aa1f843ef849d0d5a05846008b470a1e2c04218450f8c6618ac2dc87df0fc2278403086510fc21f7c28786e113d62faa0b0c6b10d5a1c2403687750ee61f84319862b02c204d42df88f3168614461168af882c319d422a8709093a1ac4356867d0ac61e6403681610c061ed458a84a100da1dd43b980610fc21f7c3ee87db0c560fbc68b86dd0e361d1493e8af904ee063c56d41618cea1154384849d0d621ab433e8563145a1ca42be84e10f3a1f4444b851122560582394c4a1182d158e3f0843116024a9457641618ee61c2403686b10eea1e743cf85630f321284319862b0b7201b403087e10fbe1f743ed8d17094e1b8438d816124fa1d1454687291629158e3f08a8f094e0582288c6b10f3a15f43e884e111d619f424e87990e1201b43ba877308aa19d43f086390c6618ac4f485110b722c349528b150e52159c5f845118cfa1ac424e870900da1dd422a86750fc218e431583fd07de102c288814f161a4a9458a872b0e522e345f89279063e15ac28b803d0ac5144633e849d0d621e64384806d0eea1ddc3b984550cea1f843ef87dd15f623cc9528b150e522ea4288927d0e362e944f5c40f1a2d27a649a87730c6618ac3938759066a0cbc4f492a70b7127a63f08a2b02162da2358c70900da1dcc22a86750fc21f7c3ee87d10c6618ac58e8c0b13c615f44f485b918062b4c2fa8bc311962ecc09a89050d5e1ac424e84e10b924a944f58727172a2a5c0a68b2d15c52e560ca8395012e2e52596c7d103260f0440249eb8fc21f74315806d0fbe302c31c8b150e52159c5fc49e98fba1f7c3f08709181627944f18455163a19d403092a70ca21b8446589050d5e12749528b150ea6128468b47098cf61c243cc86a7108b23dc204806115f22ef413b82550baa194425d92a90dc627fc6358ceb010e4a1a384c6770cf61dcc22a867500c21f7c3ee863d0c6618ac20083fd13d627a45968c5104721aac5ef84af116e22e428d88450b72301c2d190c511fa1bf46978bbd0ca2088c38481c6908b146c31e86330fba1f7c5ef84af13d2211446588e90dfa2be45de8255255327fc67a52a791e223da628c7df0fba27a433a8c51236346c435a4c51893a12842538c51254b22e42184c518fba1f7c5a68c5108020ff4125925b977a088a45cc40107fa22e245bc40724b622da5b9c30316e54a8e00e841ca54307bc0e74b2d88aa1f7c3ee8b1d0cf619dc596529f840a070a93ec6330c5614342dc5229a4fa0ac25dfc3fd07de0c642228bbea13b1fe44814cd1803a42725dac2fb058a0afa581c1e724510f8658183e0964f1d342ea43e187c22b4c5934b49806e2b92577c7e10fba2bbc33c8b4896071f843ef87dd19a22b4c3ba8bb3176a19e45814cd18fba23cc6688679164a1ddc57e4cd18fbe1f746038777175930ce6198cd0a53b068c00e928ea537422c22052998ea61cc28ead1d503694a5e0f3823925014a5649f8782a52702143fa4b5d88122d72948c03708a12d7601b8b5ca51f474420d528da3b2225a945c1a70c854a262d1850aa50f069c4d94a05834a2812942c1a511e922de31e863308020ff443f88b712294a0e8a0811c9a1301fc6845281803a06c2651c07f194549fe01e8220a4fb438c284527b8976124a93cc6390c560ff41f7831b0dde159a93bc8492112074293ac8ef0d0522f624b88a9915222f2939c20524dd49c65f3812696832d041f2526f806a0782936c01b08b649ae20c8c37a3ce10f2616d26b186e07bc616526b83da07dc67948e5867a1dba1f1c19911ca238c3ff8be701de0f8c093526982ea0e9408e52678bce49961cf8174a4c7176c2df52618dda453292fc031086149762c585830899496e015919ca4b31bac2db85168cff1d4c33f5257805a070a39ac7510e6932ae2a8844090cb21948404ca9995632a420252558942107424c92538a36165c28b525185f6078a927c6990e41493618181d0a4971524924c51b0a29491e3308650a48b16dc8d3524389e2468a920c4bb0d9d48fe205800ea47b0e8c14a8404a47719ac2274c598f2a1e3c2ef91f298af316462b8404a4730c0c0e652378a4a1c0a91ac303210148ce0e1923183ce073a917c4f7234548b625384a11c8d34de37682e11a6d48ae79185251e5548a616281c4a31f0c0c0e881e7231e071290dc6672435489e74d845d1ab94896764845d1ac1488e22e8d92a443154421f521f8bc612d290ec4f1089d486e10381e0a30346043de4d0d88c2343290cd1030931485e17482bea42b00c432e86db054a0a840e152138432) (q (ReplayFast.packedGroup 6 0x11cc1fe81d3177a08822b1c1a323a10f860d28b1683a723dc20481d3219d016e47b83e111e20344204806100b6158c4a78d3c8ac7016c1f088f7081203440308bbd15f2095432886ef0dc233d468581a5172102ae0fa81ce80b71e641f0805b0155111601681c480b703440b088f711e2102403087e10fb60ff41f78bbd15f2095413b86510d8e1bbc25d831900b633dc63f81a5010e26cc4ff849d162a07d44488c3c80b7016c3ef87dd0ea62e4c5e4872f08862ff2055c8f707c223c420480d100c22ef457c8cf304aa19440d286ef222e02ac55943e183a60f8447b840917a110ce47b840903a6003a1f0c6330ee618ac2dc863d096a10cc222863d0c6612d43f087dd07c22e3428890ef13b21a9c4ea451181a246221f0c07d0a220f82222c40107fa0fdc1f78c570106129c24c89c1214110ce31987730c5616e420083fd07ee0fbc2d18ad31786315c2198083094e0dec68281a7136612ec2ea44338c7a18cc20083fd07ee0fbc25a8c57094e28ba0e9c8f7007a10cc31c803d007631ac31e8401006e041c31583ef031e034403087e10fbe0ff418f8cf703a6112c224869b0ac633cc0b08709161e2bc43958a0883a718e401e83fd07de0c7c06880610fc21f7c40d869d088a074a40dc03d07fa00ec01b80d1080208a446b85d48c73034403087e10fbe18e434d844511ed18e647b8639088b11142ea4639839218e4219c4330896175231cc40107fa072401b8229001a034403086390c560fbc18f881b0ace283c5788a9915e9283e20083fd07ee0fbc654481b88020ff40e4803704520fbc1fb8ca907fa0fbc0e4831f1421074e67981d319ed10ce03087df0fb60ff41f7874923721d12215cbaf02722a4a06bc6e30ca1034606b863d0c6610ac8ad80290496034411a442b8fc21f6c03086c904ee2ef447b86c70976191c3ef842b0866206c004844508962a3406886a30e8a283c6798c791a2a069404390f29037035c01387ec8867035c47b87db00c21f8436386490c8e1f7c01584330e8a112c00744338856035c01580d1177a10041fe865504461f843ed80610d9209dc47b82550d8e12ec5078cf318f2338c0d2808711f627fc40d8c2d018600dc0718432941f2ef447b87db00c21f84363864707fa0fbc3f68a67177d034606b88f70fc21f6c03086c90d8e192411680b123b60342215c7e10fb601845de88f70d8e191c3ef863d0c6610041fe83ef093a12bc59a8655044610ac2258745063e283c508c1d31965283e3f087db00c21b2413b8bbd0d8e12ec6798c79034a021c4d9442b8c7a18cc257842b0fd9250e5b48bd88fdb192400743e18fba0abc5eb8777145d035e3ed86470fba035c3c783810fda2ef464940d7928618cc31580d70b7e18f425a83e11422283c03e4a119286035c5084a0f8c7a18cc25a8943055e035c3ed80610fc21b1c25d87dd0b521dd45c78c4687c3283c32b865b0cba250c319862b01ae16fc31e84b50fc21f6c03086c9037608b450883e1170928465de87db00c21f8436384bb19b233ec0448ba4941f250c319862b01ae16fc1fb81750c7a12d43f087db00c21b2420083fd07de094c03e8a0f19ce336462f824104ee29540c6813b1541283e1fb840104a60abc3ee85a90eea32e459f8241188d01f63f087dd00f9250e06b87db00c21f8436384bb128628445c68089093619742538b6281af035c54b8a0f171a196457784a718b92bbe5c6865507ee100412987df0fba0ff43cc84a718b600bc5938b4d24b62bba593c40107fa23dc5de8b2704462d625b1c3ef07ee0ff42008c490346428254bc0d707ee100412987e10fb601843648b6304ee2a5c0438c4096c70fdc200825301062a5e3ed80610fc21b1c25d823506f62d8c4d940d78fc21f6c03086c70976197432d8b8d01ae31740418bbd174a33d206bc0d71729281648288ba81af035c31e8633096a19745c68a970fb601843f086c709762ef43cc8cfb140a317a5d2c1a513652e5632e8b8d0cae18f431984b50fb601843f086c709761f7462d8d3b0f322e3e04189c71365035e5de80d6971b10041fe83f707de129c2508c4e81af1f843ed80610d921b1c3248b8d01ae433a5c6c65708020ff4114863d0fc21f6c03086c70c9218ac53c84d6970b1f7469a8d15199e1e6425085a917ad2de600f8b8496d31f7c3ee8bdf0d522cf25a3c5a50a112cd631e8633084212ba596c08909352c7685084929627312c0fb8c1e9623007420c4b0da31a238a57fc52508352bee01e81e295db4314571d0b521012a5e3f087df0fba2f6c589867917bd2a3620083fd006e49fa516c255046528ae16289eb804e27a60b2811e80db01b4353805a93c30dec0ac4993806648fa479d0c1163d22de01a800e915314ec28a48558f462262394c4c3115247220b0c16111ed143e01e845082c3058465b87290dca1bb4287845507fa0fbc5de831915ea19d43f087df0fba18f4319840107fa2e4c5c78af10d521a9c1118b3516f2092c25a484580c21f4637586508e5301842be47098cea158c57f450f977a23dc204850f0b2e19dc036870902c232da384c0610fba1f6c328879100d21b7c372834d07021c243f68cf68d6300d435847098ea61cac5ce8d0a8d63008c10280788cfb008c94f457d88121942287c67708aa19d43f087dd0a1e2c744f188cb120a1abc24e92a50af9) (ReplayFast.packedGroup 6 0x257a4c3c0bd0176261a66cc275046a00a41258c19198a33640e34cf78736101267ac5a322f933ce94687a499df168c2844ce1801208d411981c3038e334c1cd8ce08b2b16548a04cd987363362675ca090809339e33586ca99c708d41198ce1878a336614b840499a7071c19f81c2999f0bb401182170389331e2308418998b092c0148c19067e071a65fc60d0ad532e60d381a51e4132de8d385171967160c2b54385988e09241c28c931a3d2c5601e8b14937b0394029499d804608144ce49978b221dc213ec0390cda09f40f2496d98be014a1c2cc47132e311c124896d0cba195c32d838509760fc41f981a7034a40248038235137a0e6c1148c79805a06fa4decc47004606940d39003049208d41cf839b07420dac0df900d0f3226f472284a90966271a4decc47034e06945e9806f247626f422d900492db311c32b865b07e20fcc0d381a5001209246208235073e0e6c1d0836b037e075c806822920121e6402c899f130a2f4c63c896c937f178c31949b185e629524cec1c3074607124b9c2070cce070c4b4c00903c5205601e84528c3f092411a4385988e09241c283f3000a069c00181a512d2265c4df808b0052310411a825504ee0e7c1cd83a106d63ae405680b5038e06fc4ce900d01c613e432d865d0186041c8049003102a01040358799213625cc4d88985083a0c9c30f49bf988e25a412489bf138a320e1d08234937f311c12484b30cba00c468f499784e231fa4b4cc4704920fcc0d38c831926071c32b865d234613dc27884ff137e265c0588969012a12847294c93805a311a641c2f3188d31fe1248232896f19140f144b3896e18c425949c5933a27144ca86a9138d278e011909e933b267435586a7133d26764ce86ad13c531e60488e4498eb0e7c11a4c6b8e8e1d3c2c3877098bf202c4524c5d88ba106262dc5892281315e01a820d03b9314619f811c989f1d4c58b86829807168c6014c4b8c0e183428c4c4988b6106a5f8c26f007219b45f88b2a988f069c0d18f12988308dc1ce8232987b09841508232986709c41194c2d86d2059c0a94c1f890a0a9c8d18c178cda08449374c0b8cda1b3a603c5850fb5300e24d91390a15300613881e097fb09c45794bf986d608d25edc673007a2f6a5f8c1e117d708cc1e18bdf86722e6a5edc1e1067208dc1e18ba5974a08da5ecc611031d2f5e0ed82369793182c0c74bc384e219b45de8b13177f0f1c0c74bbd8c2a185c3674bb384da08ba5d8c24d04692ea612a822e974b08cc5cdc29d073a10125cac26f00722e4633681e0971f0ce42024b8d84062f1432281e0970b33a40ee4b69848a08ca59fc039167d2d8e22184d696b332246128b558342067c01a802316a92d5e0cd819d06f6054a5aac20500e52d360d0819b167d2d160d38b451686325a5a2c1a319112d0e016819d033e452259ecb3d08392cfe13780d892cf02444b34b3da1e21422429c1ed039e46b44294b3b805e046259ac19d033e0462594c6ef0a292c9e22d8681087a2c5e4578900962b19cc2274b1384e208da587c61103112c0633487c10e892be636486cf19de078257ac6ed058105461e3860b02a2062a578c29f17612bbe8449091087e1cb40e84aeb85d20af2573c6ed057d2b4e0848acf853208ca559c5870edd2a8e330916c95430e8c1ce83f107ce0b0418d48c9868e2322197c32f0dee1d6254fc60f079e1d0c3e74a9987561eba54bc2a702112a360fa8683213a074253fc5950b121d22496c69112591a168d187af0d0a299e8b687b094ab05c4519c027022d28be2ca87709423195c0e047078e0e1942507c6e5226d282611983c50469250e2ee85e30a2d23de05a80af053e041a478c62f02e6238629a88d7823e04641a09140908f083c18781e280b7016c91e482d80b6475a1b6c05b06d91fa602d8d2c8fc3016c8fd47df80b646da3eec05b1a4d1f6e02d882c8f17016c8cc470980b646a2320c05b11c118f602d91968c67016c320440580b61012288c551087510ce1a68236884b10ac56f44018482211a1fec13b14ed0fde03f87f487df2d545ab877516a5058601480b481a312ec21e407d806a08140f1406d83ce0712030c2390465016e02d8cb7086601b447b84090e120182036c63d0c6601a625a802b095d01862198027086610041fb90b30866058403688f70812034403083ef084a0904328823507021e2c03e83fd00d232e42d28ce087fb1f843ef894280d3018406888f70812194436f8069046a0e048e686e507fa169465f87e91865109603687df167a10941fec8f70812034403080690ca208d468286e5069a0ff469844258fbe2cf403688f70812034403080690ca208d4372834d07021e2c03e85a5198a334c1fec72b17390fbe20083fd07ee0fbc62b88f7081203440308651046a0e043c588d7188d058647b80d10fc21f742538b8d15ce224458080310fb6144462d8b1302c2109435686ab16511096574842515d5235e2d2807c9173180c1e091b4908b12ec363481b8c060f0444c45638ac610723edcae711711c2606888448c7345fc3de462b94fe2b3c09c8b9a8bab16dc0aa42af94662a8c0a08a9e80eb03cc03a41d3870208d20afc949107a057a036c06d055d01f63f087dd00fa2cec5a286a7168501f611c87e10fba423403e405b91ee016c3ef87e100c2034434e84010d36))) (q (ReplayFast.packedGroup 6 0xa14362874314b14bc60d0819b13fa15b41428adb0d762a9a977c1a103362c3409c89fd0ada137c56d86b915a92c360d0819d13ee15b426f8a8f0d722a123cec63507ea1dcc3d7819b033a28843ce8a92944304e42ec8ade8eeb066c0ce819f144204e450d44258fae0cd42c08b0d0eb50fbe0d0819b032206740cf8ac1140e2ebc5388a27175a1f542ec83350b021d6c4998935122215b45d586b91742180426f88ea87c718d41fa87730f5e06840cd819d0c7e0ffc0cf81110fa610943ba8ac1140e2ebc5388a270c0617649778293051e0a145d58afd07de468c34a86970d7a2eb45cc8ba10b02012c27480bb07c54bbe0ce8a710c6a0fd43b987af175e17641cc819b1582180c1e0819f144e068450387d3032218fc1ff92ef1136256449b912f0e4e4bc45d591a30cea4bcc5d68693173213a42bf8898a5e718d41fa87730f5e2ebc0cf8a270b021e643ae52f18322226c48c819f144e0684503863b07f613ac2b688990cea16043b78baca5df066c56086030782067c51381a1140e1f4c31d83fb03220cc41938335065a2bf45b68bad16ca44845d584eb25de1dbc96b87270e822e8c8978ba70ade3082977c6750d321b4c5cc89170afe23aa890c63f07fe1a548d1477b81de1ffc3fb4777864e44840c04425833606743bd877708491dd60cd819d0eea0ff61fe8ac6a5db1c3c3b852eb84d21012974c78f0dda0b0c57a83cf25cf0cdc18f52e5852a094a1b2c36505814b8e1b18234a5c3193484a52df8c0a15922b9c45b0ae54b762bc86f50eb14b6e2f08174a5b32a8c3e752d786861c4c3b852d5853e0422969c085000d4b460d28006a59f11442778452a59b009421752cb8bba12d2964c65d0a722e2a948c46b2521317600b8c5ca58f231424d4b8f86f600b417382bb0582191c5988235038a0a541e58249171d21de43b88cf0562142416292c58a36047a961c37b04694b0630b87ce99f7177443f84f519f54afe1398263080912b601584aca57b0b0419b82c2a57706d459982b0a5730d3411a4bdf8786071c5ef8b36a56f119c8ce52b58a5a2f3243fc40710fd4ace00f9094a563198c86f52af8076036a956c66508d2195434f4c6584823192955c1a103362cfa8e2c7c123894aa684182b3254f095421952a5858a0d34158529f8aa232c2946c00116794a1e22a81e70d4149fe3299246a1c343840d8527d8342067401380ae800b001493cc08718c500160d0819b033a001413b80d9001202bc0418c42800b06840cd800524d709dc06c523d984a07b46444005800a48f292dc277046d48f60448c84a43b1d7c38e51fb8cd21b9c3284005800a18fc31a84b4800b06740cd815300120684056849d0b2e08b406f84bb000a2c728ebc799236147360cd819d02aa32128dcc12517ce224a8dbc3990f4946d6329875f0d4146b637182bea353146c08d5199867e0cdc0f1490188c21d4c20d89010d05347e1248d1ea32f169c285518988e600dc227517d89862bda8adc07900e6161427e86328adb0a4c27586d28ad315b43138568a29302e41de8180a28f0ce414b81d5045143e645790f8a1e3185c0c750b38b16160c2284aa18ace1bbc550424f849e0944202508d8a0e43c420d49019146240267bd17b05ad32e636d921d2345324e14a8404988f19c48b34b8d8b0e1daa029c80700a5281628d8118937705940a94969840a008c01a86570cce486c0e2867d0d63078c1e5833700b5013e65c8271009d12de01a80230d620d0419d84b70389208e12582348d6301cc41186b092cb2f14202418d87aa185c0c6404f809e08da4b0c51b0239257e24b8a050d650e162ef87ae809f32e46238b45009e0984136822d12be10141c2839b03aa31e24afcc471972080c649895d85da06fa027c9691972311c0d38cf707f2080c119824b12ca002401c803d006a040c4ae8e591d9e013c1a0833b038a19140ef404f834e370c65c8c470406013c241865d1789257665c8c47040625744b081de92bb0fe40818c47197234ac1018969034e0cf419b833b061e071432e8483178626ec6a58d6112be25724ddc1a7171a3b2c7698ed108be1d4c4dd4b8d834e013c7074965988e32e45c68cf692c319145e2495d8906069c0278dbf1b7a370c254845b2119013e072895d12ca013c4b04cf799ee08ca57cc66d15f133de65c8c47168a092412284050786451c65c866d188e2d141248245080a0f244b48cf70c6e34ea67bccb9168a311c1248245080a092c10281b9036e0dd48a0811d24ce045a4b9c175023525a665c8c47168a195c103866719ee1a744b490a112e608cc508c245142125ce130822d12e5428611a82370492091484fc26d0809257e4c3895e99ef2d146238cb9187a25cc5088b1292d3199c103865706860cf44b481c49423092433382070cae08b490d81df00120f0c0e28337080925ce1038657046608d44b98a1104da0cdc67b4cd984963362722c4f11c89427619e8404a11b000c93550098cae401e33191669d73196c4014e458d7a2da48d14cd999b208ca69ec45b08312cf62928b3c9a77468c3644d358eee1dec4ec4d318872142a697c6090f121f3a696c3d3079208da693c3cb19d134763c88d178f2a1b7c3d84d158c260f3c3e74d0b8d8e3416367829b8536468a67dc6050c6616142c1887e980f18146034963894610624afc963017e) (q (ReplayFast.packedGroup 6 0x4e40d089fd071618ec1fd88210ede47c45108adf0cea1bcc3d28947122215b21afc63b0c5a0fec1f6873f0ede4b648f8413d82f604e40cd898d027a06741af83b1075e0ed45538ab102221aec56d83890b422b7a18cc62d07f60fb43e783190dda1e4a2d0cb450d4e42921c4c3f50c6a1ebc3d883df0b410d7e0bd813907c606840cd89fd01d606440ce83f50c6a0d7c1428293154e2b6c2ce86bd0d762b2c56a81111a3a13a42ff87af0f7a2884610435f82f604e41f181a1033627f41c5877501d618ec0c8889b1126252c5f3841715960e24555835f15ba2324379870d144218ae3d28ade86bf05ec09c819b07122aac3ba81a113fa06441f1838b11262f9c1f284171596167456d883d111e221c44d88d9129604f45a283f50c6a0d7c3d886f30e322b5c2e98162871306440bd813907c60e2c4498be70eea0e240934163824e058c295804321f90d7e0bd838b027203ac0cd819d14422b7c3d286f70d521bcc55582af178e0aa41af459d8c7e0ffc34b91a2882f012c09343e383361f643eb8adb22422b721c4c19b02f604e40d089fd131a1dd41fa863f0c6a0ffc0258acb07121f643ea8adb0d0a2b7a1c4c17b033604e45a28775034227f409e8043000e22940258acb00820b144c6838b01d618ec0c8819d0c7e18d41f2883d02c618ac1848ad7082e107c68d84890d221a1c328916d0dd6151a184c19d033e46a20bdc19d07ea18d40cf830915261ec40bd870d0e16046a0ecc049051e2d020bdc63507ea06741848a930f5e1ec436f86f30336291c1d981a113ee260c3ba863f07fe2a4419a858107c6468c547829309d616740bd8389070e0d3c52b8a610e2e19440ec8a53009219e43ae8d0712660ba43ff8253011603c20ecc3fb07fe06dc11181d9046d05ee0ce81a113ee13ac1498581066a1f5c379819b148e064444d888f07ca24dc43488250eba19dc33c8a7b14a605ec38880b9017629743628a848e23066c0ce8a47130606443bb825d14ca168452e417b833a06844fb819b148e18ec31f86010bfa05ec5428a8b01de110c02084868b430fec1ff86c103aa2fcc111459d833a0c24549863507ea345c3d743e3833a18d41fa87af0f621b7c4c1879507bf18b41f689e725b10c260cd819d148e0ecc0d089f70eea1e5c1c6830915220cd42c083df0f220f8c33a859d050a0a4c52e86bb151d16763cb8791066a1f540ce81a113ee066c52381911136223c48c8869161a44a454786b90d762a1452e80bb04b90f8e19a87d5033a06844fb81910c7e0ffc8d18a8f05260f945c183e28aa71b943c943e38b020cd409243df8faa06740d089f70336291c075862d032218fc1ff83ed07be1f3c088860307c619d48d18a8f052646021f1c19b033a291c30187d5034227dc0c883e3151e0a4c275889b113224dc3d0875c87c7066c0ce8a470c061f540d089f703221ef44a9895712b2463444d875d050a1e8452e88eb0d7a137c54243df8faa06740d089f701d6066c0c8872707be19d43ad892b126e45fc44d82850526297454786bb0f7204421efc72701d61f540ce81a113ee18ec0cd81910c7e18d41ff91a31a722a3c14986770cf21a9c354889b14f6294c3158a5712b224dc3dc875925ba0cbc08886f3151229845e3841f0a8e1ba416187430ff50c263cb83090f2203ac65a435380f6012461f43098f2e18ec31683fb07da0c243e7876d0dbe1e4a184c79701d61ce43c98cb481d718b40ce83f50c6a0fb43b987af07c61f3c33483090e721cfc39e80eb06a60d6c2a981390856260c1ef4553833618d41fa87730f5e263456f83df992e1e6415e8cad0e2219421a9c19b033e18d41fa87730f5e06840c8819d0c7e0ffc5608a07175e29c45138ba716da1f542ec83990aea17f419383b90f3232b43af91a317560a4c275889881d71dcc31683ed0f9e1c9c31a83f50f5e066c0c8859d0b4e16841a9835907fa1f54075813b07be2afc2ba842591c623742a940eb8faa066c0d08191033a28ec4fa8a6314de0c9c1dc85750aa6237c46d879f1066223c44a80eb024d0d4e0cd819d08490c261f1863507ea1dcc3d7819b033a0c241a98425828a05043bc8a4c86a71dcc31683ed0f9e1c9c0d0819d0f3a0d4c21283df027627d427584df14e61ae4535442586b2160419a863507ea1dcc3d783fd0faa16842ce81a10322067431f83ff084a23ac33a893523461d643cd889907de04ec4fa829314e50fbe0d0819b13f60a4c56143538c6a0fd43b987af07fa0d6431683ed0f9e1c9c1f783528f3b066c0ce8ac5027629d21fec19b033a0ff21f7c1a1033a0f7c09d83bd13ea296c27586bb14e50f7e0d0819b13f613ac26f8ac30d722aea1acc19b033a067c50b813b143d0d4e1ed83df0b4216740c8858111d624d41f743098ee618b41f683e30f9e1c9c31a83f50f5e18fc1ff819f0612468c50d8353175e289c5d683350b021e74419812486a706840cd819106a60d643ba813915ba2b7c4fe888315b5286e0d08191033a067c5388a93152227dc50d8a8f06a60d64441c7d5066a1604149889b0f3b24dc1f7c7990eb10c263b9862d07da0f8c3e787270c6a0fd43d7819b033a19d41f7835b06a60d643ce8309152204e456e43098eea1c9c0d08191033a1f5c19a85810eb624ac49989371106244444d92ef084a4bc409c86010bfa27dc5428a8b0612) (ReplayFast.packedGroup 6 0x66c5618163034227ec33a8699153601240788825122e1b4a0bcc19b034227ec0ce8a3b0c7e18d404580930ba22ae209ec63f07fe04f20b1c19b034227ec31f83ff09d613a45618ab7027b1a4c8d1413b8152066c0ce8129147617340d089fb06b2064431f83ff11d6225c311894910c644ac4a6883302762b0c8d191210d262a6c55b8331082d04ee054819b033a04a451d813f0b9a06844fd835901d618ec1fd83f50c7e18d4368829302761bcc3d887710eda0ff433a86630d4e1aa455c82af027a2af40b18aa9065a30d420b808b0ba22ada0b1c19b033a28ec1cc816301162ee20b1c3f50c7e18d41ff82530972195c0db841f0d3d04f60cd81a113f6067451d83f507fe1bec3f88aa90116094c0d481b71536012419881fe8277066c0d089fb033a28ec5a283f50c6a46dc56387b10e161c3455e8aa9065a0e4420b8162825306840ce80a9027627d40bc8a7309d60a4c0cd813d02221f4c09485f706b203ac31d83fb03220fd431a87bd12aa255c48886d30cea05f43d783fd0b9623ac2c0879d02f61dc20bec3f50c6a34720bdc6f312a247644ab8191033a172c3d288eb072615ec52f871314d905e60cd819d027a04443e98129034202a409d89f512fa17dc1ac80eb0c7e0ffc0cf91a30cea05743de83fd0f22254c4ab89590b9646340bc879d22421a4c1a98a5082f306840ce89f503220cd42c0875d11d61e8c26f889b14d60a1435e8a5a827b04a40d0819d015204ec4fa897d0bee03ac31d83fb0336064431f83ff027a29cc8d186bb0d6e1ae40ae8a5b14d6037c0bc83fd050a02e426f8c810faa1f045518c7d0eda31ec3ce87550eae215209ec19d015204ec4be80eb0c7618b41fd83ed027a05ec3ce8cb50f820f6a0bdc1a1033a04ec4fa8a5b017213ac3ec85f706b206442c0817b112a20fc8a4417b833a25f431d81a103360fd431f86350b96171c2cd8a7714da1ec40ae81790cd61afc06f8c7718e619dc29b847f14d104f609480a90342067409d89f509d61f644be85f706b2064436086c514d602ec0bc813d0f3a0f8c537857509b904f62c0813c82f306744be83f50c6a172c2e38a7714da050e38287b0827b06840ce89f509d60a4c3ec863b032218fc47588950c46245c46388270da6131c07786750cee10dc020848714d104a60d0819d015204ec4fa897d02860d640758b4503360f741e08179077a0ee40888a5b14c61aec1af8a730f3a13ac5b5804900861fd4528885b071207540e68cf90f820c62054c19b033a04f456080a9175604a41e083bd02221aec5a94129833a04f4538819b158226dc31f83ff01522eac8d1815d08560e642ec819f144e04a45d68581066a05ec0d08a0701d606440be81110c061ef44ab895911d6226c26f828517421af45a9417d8342281c0cd8ac103221aec35c8b5317420a1430084df113105761fa86350f5e2a8c3d840a9833e04f45138129175a160419a817b136e067453881a1140e066c56083fb03220fd431a83ff052613ac054842b0f5e1ec436f81d902fa0e441ca815d16ca2ce454087170082012457e81b717aa457c11541d9936e067c51381a1140e066c560819d078205e41de83b902222dac5a98b6d07be0104024914715f905f614991b881530a4c2c08335073202a40be91b88153176427580a8825305ec09e89b7033e289c0ce8a710342281c0cd8ac101d618ec1fd819107ea18d42ff812906620c9c1968afd16da2d94890835f17560444275860303b21ec43b688c908561c9c5cc85d90afe22e20ecc19f144e0674538819b1582064437987130e1a2e8c21585d30af633ca0bdc13d136e066c56080eb033a0fd431f863507fe1f643e987d518362eac088842b23461adc5334129827a18842ff817b033e289c0ce8a710342281c0cd8ac101d618ec1fd819107ea18d41ff83e5233e224c4128b830b42476442f8b990c3a2bf40248129174607643d88771085619d434981ff175606a427586a901e22ce404582528c3b04f431085ff02f603ac30e4621936e066c560819d07820ee4088835f16d917fe0ce813d14e2066c56083f50c6a0e441cc8b650bfe10aa30ec19f144e067453881a1140e066c560863b03220f948cf8b8323b216845cc88c903b22e8c2bd81248b432e0c2bf841683b31bcc385842b0bb21e920bdc1a1140e0a3c1498afd22422eaa09ec0eb0342066c0c8819d0eea05ec09c838b131a27f409e86190c4218742bd85750afe160456b8ad915962b740ec83e302221684315889b051e0a4c54e859d15b518ae31d819b06620cb454e8aab0e2623222d0c63b07f6066c4ac894b0f761c9c3b686f30e1618aa1f1c63b0c5a0fec1f6873d07b71dbc96c876c83b3066c4c6819d075e0ed4558835f022104f60cd817b027206844fe898d07161dd40c8819d027a2a74024828f06620f6c08883e315b61f6427581d9075e2ac41af8add0cf22a04198828f0092066c0ce83f507fe022c04882af024e094c41781a910c2244a0ecc33103b10f8e0d0819b13fa064435c86bb15aa037c55384df0e2a0ec4609877a87b71dd419881a1033604e44fe838b03221f4c1da81d8827b066c0bd8139034227f44c6877501d606440ce83f50c6a0f8c09e83db064e0cd41968ab115ba2aac8908adb09d60d7c08885a10e4e1d0456c85fb0f76255c4758a210bff1c343d845a18336))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c7618eb3034a0074250879f0fe61e6c28d80890b2e0db475147a38a4a1de43d0cea9034a1e7e25086431146107420a800121e610e487c47758eea3b0c7598efb034a168c250879a8f3b0954950479b8c86230c45190c521da124c6988b108eeb1de43ba477b88b64a3a3bcc5250eef12842b147758a4a3aa475b81a50eb7168c8774759a54e420a3abc19f033a046a3aac1b5047208d439fc34d0c551ce611a871994120e0a38bc2fb0f661d3a38ac24d17f11c4e25d82550d9d1c462928e8e8b7b16f4021470ba282450c2c4844c8e0f045c8a5811e8e0b0dbc1b1830d08091b1612386bf84ca08ca35bd1c70a111a760438bfa8d271f4c40d46918dda4ba2343c01712011a160d38aec8cf3021c8be462b834642fa1d7c03b196d058e1d781628c47069c96944b7840a12da2b1c01d0ac518862038cfa8c3b196c5ef461b804e23c230cc02f105917fe0d191348bef021c84c45f580861fa22f9c6e12355174e0098d088ba309b45c245cda5aa2b4a2e5cbdb229d170e1308b688b8313fc60f4075803e01d2078c66301e103ae33180ea8b4317648db459d807227222cdc659005e15148ce42278dde1462112c22707f208922c0c479256915fe0138c0e84fb2fc413e457b8cc6211a2a9c6e5226514ae3728b008a1f1b8c57544b984e2302a215c6ef2299107e33591ee882f067c47643fd8ce620521f7c66523110f961ea92c087c70f5487843df8ce6143a1eecb5512d10f6e1a48a2e87b313fc54b43bb879234ba1dcc5e915310e2637782c286bf197492f43598dde0b021a9c5ed11390cd622d833195de1a0a197c52524421544845432d8b2e152428c431983c607941018201213d0abe1d585e50f5d07fe20486730ca1076622d8b10839b0d8c95f417d8b8618942e0417b8dc61c820bcc197065a467a0b1c387064a1fda0aec52b129a20aa0a3c6dd226d051686581d0828723a438141418ce2194209fc66121bd04f625d90a8827706840cd8ad5141a02e45ad41298dce157c28c41278dc60bac16041118436070a021c043239903c6329875f0d3503ae329875f0d3902a62a88b72808718ec1fd81a1033606440ce83f50c6a067c07580a901e205140a08a1313e204a452487d9052613ac0938043022205f41da87af0f7a29344a8895522fe172c1c691d9122222543d286d30b021bcc33a87711495010e093819d015203c40a281a1033605044f88129149213ac3ec8975028e06441fa86350276010c09e856d122e050c475413d815203c40a281410276049c0ce81a1033627c40948a4909d60a4c3ec819f1426051c075863b07f606441fa863507fe19d409e87270f821ebc52685cb071a1aa444b88e311d60abc8ec918d0f4a1bcc3b88a4b066a19e419783e5146228dc1d781b7178e28e41898222827b19d4021819d033625d40cf8a130c760fec1fa86350ede292c19a813d027e050e2e585c7149a050c521413f827606740d0819b13e213ac3ec819f1426064493888e2827b06740d0819b13e2067c5098b4502f5010e0ce81a1033627c42758293033e284c5a2863b07f61984335866d0cd21b0435f876f146a037c5208a4b017a31f46388c7718d219dc33c8aef0fce010c5b5413b833a066c4ba819f142615d42c08a4507c6292a093c19d015203c40a08145033617cc52085f5022225d41fa86350d7e049c1c68387149a28dc3d887170e0d049e07880a9028a05040cd819d0bea04442f98a410d8a28d41d8819f142625d42f88a4507c6292c19a8619034227c40948a4909d60a4c3ec863b032218fc89483e50cea19dc5c18a3d0886121c0208126825302a40788141028a066c0ce81290bea17cc08886b9148104a605480f1028a050409d8129033606744ba863f07fe468c0ae8a4d071a172c3ea81a113e2067c50980eb0c760fec0c888eb0c46252441987a50de604f451e804b027e292c890876d00f6154c61f413f8336067c0ce8a13066a049a09ec13b033606740d089f1033e284c09e859d149628c419a8049024d04ee0cd819f033a284c2bf8581147a04f4525412981e2066c0548145028206744ba863f07fe468c0ae8a4d071a1f540d089f1033e284c07581910c36137c2748a41147a1ae435e813d022228d452583b5050a0cd48c040f1815203ac0d0819b032206741fa863f0c6a0ffc1ac8129131228ec4fd817901e21e7419a813b0c3613ac26f84e915862aec55b86b90d7a1a140888aa507fa0efc1428399230104ee054835901e21e742c0833502f2066c0ce8129147617340d089fb032204ec08885f50c4620cc09f841702c62adc024859d153504fe054835901e21e742c08191033606740948a3b0b9a05e409d81110bea23ac48b894912ae06844fd80eb07ea18d4561856d02fa1ef43db87af07b21d4c3d283fc827705e4054835901e21e742c0819b033a04a451d85cd032204ec3118335027e06844fd8b4502c605ee02187f282c720cc093413b8152066c09485f315761b1411b40f182f2066c0948989015206740b180f1027617c42fa8abf07c604420bcc19b025226240ce83f50c7e18d41ff87d90fa61f545618111158e468c1ef87b081e3066c094819d1476262405483590c760fec2bd85750afe2af455f8ab707c6044409e83ef02f203c43b7877125ae1d043858aa9155a0ff41c9832d07762422078c13d07de) (q (ReplayFast.packedGroup 6 0x59408c47b78c922d22388c2c50c921ab441e87110346007401388cb218206cc0f691db13f91ab616288d90d5a3aa43db81a523a127f66b385251ad527ee31885e311ed232631a88c892af191c1b782c30e870f2c11b43a386c60e8c11a46918c8e0df462c86910e860b0a388cec30a4a3afa0f5c0ad1a5202d20edc36d03b607aa1d2c2f9074a0462349c34118b5076e206865f03b6146c3498027166a1c424a8c19d034202b24a4c15b0295076e0ed88d98eee3aca0edc1db058a10343248027001e00d430d88c90d5a00d44a4804f05ba23645eb8388919318fc0ce89528f430e941d1895107e60e941d1810701591a4e32288dd04e20be4107833703bd076e3d0869318e6076c388c2dd0c8e236411a82c3046e0c4402d41db83b6255a349c7110f41076e206865f107a0074162864511921a4c13881db05f227de10781de8f430b143d08e809057082c20247a18d5a3a3a37ac31303bd1a4e1d1839b046907ae1b687a11056146c0f58ead1dce00740d186470a2e165c250869324b22dfc74e469398e20b14775879913ea08e44fb41eb8c8e146c16289fd034a07ac63d8eb3003a232c32190c12136230c92a81b5011208e44fd8ea283d727f428d8a07141a00740d286470a2a152416288cb0c86430448288af036a06cc21f81e703d207ac22a840f08ae08e4323851b0a2e16ac92c840d0cbe14a429382350e2a1e2489e837d05f20d0c35186d10daa12bc11f86af0dea2f8456881930d25283600e81a50c8e146c28b8597058a232c86290c1127e06d411c8a0c942713e42574a0d846a0d3440a8c8113ed281e0d286470a36145c2cb85150a92281c92c8b7f1d29281e63381a50a363adc32188af087e103c4fb823923ad27f628d8ea9003a068c63486470a2e165c16284a1119642948608089036a3a5c11c89fba4b227de50480270d8a08d41cd840506820b7408c8165070527d60da86b511f2212a40ac7990f011e8640a87a093e32d4421e49e984ca10124e4c6470c8a225a3d0c7770f4126de871850693130f2c02d47a19d5e1e847564947a3aa4a8a1b6c36d128e20aa4c1c64912e925f6458843e928f0c2428d86490c8e27ac40a85150a2e1fc44a38975807a2f424a3c9110b121814319840d0cbe251c2b54969804e05c412680ac92af3b342928ed092a712bc47b41db85f6076c0308c9a92a302d427c80ac929b0f0c202494b8c8e19142ab90b30a2925267568d5f08ba439a46cc36f11b1251e32286d50b7e1f048424937878a0792499c7c10f1924ae01a820d03c52466322818f07c60f4436749178c160622489c3d1031d2446013853502e6047a484c19f033a045a480c299020d23c62ab847107bd23b615981e705f6077a426c1b315c6213246ec271188123661b192eb11b1232613888c891b30d8c1198247080923263228237046607840f2820f1a4e2e6a463c85110fa215245cc2710b952276138913090e721cc38148978f821d1a449c5a50931221e427887b10ab21540d948838c8e19143a587470b12183c2b2485583ce494484047b790aa1eda430c313057d215600191fe907b3acc2928eae905b068c47d882790a207b467287b913fd1ede20687b70cbd1fde2a88c048f4b420c20fc25515e50db67478e811056191c1b687f71d2220b43d2883d0612146c28a85170ab6155c01389eb0fe2047c0b986330b7e107c3b98e8d0ea6209a423c4a1092520f6747851b003a068c29289eb1d3e20be04487f28f4b146c3238ee70a4a1e94771482d8612146c20686471d863af42928ebf004e14543f8811f0ab6155c0b986330cbe107e264841f08da1b541f7841722820d24351482b8eee3a02413c5571d261dac3de8e85063a0c0c1678b6090430224003481b86062b323fdc6450ff5205674785251d151ffe16792348ff711c434586330c121b1a3fbce8106da1ddc388851b086e191c3d28e8a8fe3009c08e47e990d209723d2c0270f4a14523dec37d06b11eee0f68ce5039e1ee611c8a2c8f6f47fc000801721e6357c25d83ee865f116c19747a5823a145c2c486050ad51e8e2ed86328e7b154c38a909d0a5511ce01b847308a10db61b6873d034600743bb87a30a36191c74487551d151e8e28d8525004e12843cf89e91d451e7e2d2808921610ab611c92b90559123e24785088f370dec1604757823e0afc8ca830d0c791cf6206865f0c8e3aa47568eb3034a1cf428d85251d5e1d562af85148e7b192439e8eaf0abe1d5400b8b491abd1d562508c6723fe228484d91030eaa3a5404487e28eab191c32285150a32176c2cb85b3092612ec226925d08da18ca39ec4a10e7a4a348bb84988e7b191c2cb85a30b4a3adc74a87c107021e52382c1b30df21a0a1b6ce8f081a197c1b6873d0c8e1b143bb851b0eae1c140d188fb0c86214445188c3003a068c32384a116221d54766879b24b249540448e988eab007416787548f371d5c2068ed5244a475c013811f11a208e40b88cea8e0b0afc38291948d5b00740d190c511f6158c47e88510e061ab40da473d8c8e3aa475781a50942190c4518c5d1abe007c39e84a10a36145c08f859702ca42940448e948e7b069432188a311f61fe42508c670c8e19148ff84150002115485290f30b2e12ec8ee85170a3214bc2ae86330daa1b1c365873d04aa48c43514775a5a223ea1b6c6c50eea) (ReplayFast.packedGroup 6 0x2cda6fbc16503d5174601a85d09587021c5614a71803629c21d7c6eb075d2e6601a8b988ecf19943b344b787f212da310c6211819289600e8a2498fb195c63e4c3f8ca630fa13cc67104f128363388a0c9813194c6044d1f805a347a3e8c40b0fa12c3601d8b0c903f19b440f4a4b805a292a03ac03300e92fbe0128bee88e71994239427da55609f203bc01f01e600cc03b4dab86820be269ec59702b134e694b8b789a6704844b04d318072003c3268d1a9a5f00d45e84d298812428a5a7c1c7169e070a5c8c2711721346e584859d165629141e18d329a2f39143644d11855209c440f81e106720c6c1e78af89a130a9465c4d07953e2be263dc46103ee26f2639c02d18e52d361258c32948b19c401c826f169a291463d4d058cd64592681c1ef17a933ee8e286cf09ee0a6a67cc8e70d012e160148b849057199c2ce8039169a09e4107882a947b00e451e4cf384720d341174ceb858a048408e46b18cae1ac25c1c03d1705307e01c8667183d336601c8bd0996f10248ed4c9ba28218bc0ba4c818b4a000a56bc0230389231e01e801d0a4a0b3c4638ad698fb002c00686b098f716741378279174931de18b83390d4531ce0108da098e3086c1694c69802e36aa633c40913cd316e01d8bd0989300f48674c3f8dba48724cec551133930de45688b1216a30d63fc918e80db15440364c218a4a423a60fcb4d04de2cac2ce823306ee083c5cd4c1b8cc245925aac66d1e59267600e908c8cfb0bdc39145d1933a2d54102867d048a17424dbc643091e1fca001c003000243bc20990a480db26dc28388cd11aa422443e9235058a0aac03649b78aa226dc8634c138b061d2a13cc31504f207923bfc7d30faa1dfa2e8c5d10809303e2a88506981732d466c8e1c951f006c54746b18cce1ac2604c6dd0ebe1c6a0a0c6dd02812fee3fc87b8944319b45104bf9a11243043dc4bf7834a068c7b44bf386d208d2596c5a516592fc6151810697d708e456ccad904692d3e16281e7169d1d663ac90c697c3005c6d449659a3e259209ec64311a624e42d280890279299e53381a70fe92f7e2d2917711252f6e0438ea294bb0b1452e872091b7236c2aa413d8a9204f42294bd78a4a43ba2dec3ed0c6a0fd41c185bc97ab49dc0d84bbb8472095454947b983de1ee2417c01d034620ba5dcc2cf1f611d9e23887670d35297e1628a5e975f020c7104b9996aa2e624acc087010637da272c6dd175d0606897818109ca25625d7c75f0e412eb612587e4975708e435a4a9180362a425d3c5a909311c763af81c70e420abe157871c9747101495f8ba186ea08ba5ccc99d24e6081433e81e3038a0a541e5919908092e5626983ee8d63486c10381c50d62070a036c06d03a12db65b68e56970b3364125895097072d3413785ca96ff1c8c38d834315652dce45188c31812106239ac7350e412dc611c822e96db340c66c4b6b9fce195c8354b6583b637c2517c4a9048228ba5b0c24917f12d6e79586531e512d4e00d8e3a9683005c23090fc95fb007457e4b3989422c02268c55f08a5132e26884cb0c652c362b084d108a52c0645188c318122c42247c0011146234c247841c91b3236420e4afd83461fca576c85b03a12bae254807f21fd2b8e1d5878e95bf06940d18fc2944f426c58889052182289a56ec0f3015d2b6e2d28b7e95b308cc1a68b7095af2354452920b08352b5604485a5214d224e044889295a7022426192d3258d2b4619e8770959742b406c82370c2a2b1e1e3818a958b1f049204ac38986444c49844918922142a560c2a124852afe1bb82368db7191c8fb46d9a38a281c36c86da957b0b3c51d4abb869a2c4a55cc627031d08461088b94922f245c89e83e30f292ade2928c04956302242d28bf7155b14945a34aab8c46130c46291c89023204442740d181a242b2554c2cf003a28ee0d38a3b11f52a9e30a818a954b12ec9034a9d8f821e5254dce0b0cba384254bd0310cba3f52549c1ef21c24a82548c4a922012a3e0408006927b069c2d3835b127a2052545c2a104a52a2642d887b25512a0615091a294f709c49394a779d62197476d4a75a1860ac2539c7c104e22be2538c4a91a7929be2928c4894db0a741294a69902e0302533c87b0561299611481be94c70d345ce4a61a3a234f251bc45d146d297e3cb89f494bb1d443414a5b8b2e2eec3814a5983de213c42d87b983621ee49504a5793fe21f40f38d110561294e00a8d8294a3079419c81e0949b03cc0564a4b842e2572524c799246d291e3e086c8948b0c3c0f24a2d945a030a521c30309c528f65a6864504de2c242ce8beb165528ee428887d257528e61a6925a946f30dc62e4a3588b63692518c1e103ca0ce4115470583ee1c12517c64311ea232c45188f921822c44513c6b30cf64a024a0cbe912822052510c2fb103d250643e8940943f117421e4a1b86fa08d235bc5a501121ada50bc45b186e0762506c3131611281e32287c11a0a47124fed1a30d95260e13b823291b3486445048c986de1012388c24d25c51ab6312862f0ac90db620291a50c7615920edc1db13060db2224c60724c50db60ed844906d91a460f781ed1ad1112638886ad0c8e146c28b85150f6e1a4c2ab855b081a197c32480270c362f4446487a1023247cc319844902ca16fc34882f9067e0d0c36a86a2907b))) (q (ReplayFast.packedGroup 6 0xd4c1c8898082f3025419c804f056a040c0b1c22d18f1040e0248277009e02540b182b5134a0dbc1b18049016e2d14081830d080a08cc13f8b45034606945cd829f0542263c4b589d50656137c27581f901de209443141039342013c04a8163056a26941b78103009202dc0d181a51f960c7c0d181a7034a0c8c19e833913ae263c141825b10da217c44081fb0ea60b5a0b1d25b009104e61c385ee820709f40244095809209f40d2809503463c42073c6ef057d02f61b78236812b013c17380948173039c4c54095935a025405e886d017102f64d68095110a058c05e40e787ca277205ec9ad03aa069c4d283251102013c1b781fd168a068c202824501ce266205cc049016e069413b825f1341025602483b704ee2682024c04f017a012404a82e103f9025605e804f05ce01240ea8095168a013c1b78405017a012405c822d05b643ac02780598c8e0afa024c0bd017202540278b45034a0f2c121840506160b6c19e833b067226944eb8971131e01644da837d045a07040df865b0052008c3d6810313b225ac37b80491b6d016604a80b907962d1402780bd0486101419e89d70fae06e44c582db067625c44d28059034e0e1c1d98179027222241ae424386c6187a0fec3630575075615d804e8273262c0c980b9079602f402c8095009e2d14202832305b60cf419c89a513ae06dc4ec813906fa08b40e0865b0f5904e64c5804f13c226d44118139130217b40ba41b98796013c5a28b8f030d06de0d181a707261bdc67b40e7871e0b4205ec0ed04e202e202cc0b904ea01644b5828f131e02e41458999045a02f40db8095009e2d140d181a50c82101412682bb03aa3aa40738e32836f013c19f8339057502f605c805912d60a2c4cc822d05262754147898f012a256c02781b70376092c1ac80bd06720d1c10c89ad13ae468c35d90850c5218dc4ee85670e5617f205ec05912d60a2c4cc8249017202545a282750809016604a895b017a275414682911332263c0fe81b90496040c02c800e83fb02e4116804f168a03b40ea826d0c820aea076c1a3034a3c4205ec0b9012a068c0d2848509fe041405e91a304e21af41f78823139a2b7c2618ea8817b1214027809501722d140d181a506c60dbc116840513320a244c7820d042e3c4205cc9a101720a1c14289d5048625aa05cc9a104b202540278b450346069405e896b054e262c05c825710da217c44280ed06c60dbc202832302c626b419c833b131e25c402481f882c70c8c0d381a5060d03b64d081a504b202f44b582a7131602e412b886b111221a40cc8095031e2d140d389b503fa26040b1835313b21f541c6888f064603b42024163875208ba076c1a713420964153898b034a02f44b580b904ae21ac44489b503fa260443788690332063c07689ad136a0d4c4ec87d5071a058c44789a5064e042c4b840ed936a268412c80bd12d60a9c4c580b9009e27840c781a5079e0c444ee8e971d8e04e40768d34854f08dc027837b2279096602783bf07620ef44ee89b513160dec0c640bd9342069405e8258848702540c7895b009e068c0d284ff0b8204148d18661188208cc722824b1f921eb47e6879913b1063e898804e817b013c8988095046602f408280a50142092c12689c11302090c4ea818f04cb0dec0ab4243820e068c0d285c123461c942508fc0831f21a44358889009e2d140d387d90d4e27643d687af0c4a06244c5818f119226d40fec13907160d720c7c195009e0c8c16f888f0722269205ec63109f213fc4e089d50d4e2a644ec4095809e0fac13f83f304ca02544b582a7053e0a8c421898f017a061c4c540bd809e210c4cc89a1034606940c983bd04b221ac05e88670116090c50d8397072a2764076c353130102f64ea87d91332068c435886910ce02f44c08395111e090c1958333012e1aa44d289d7138227643868bca817b05d42f585ed1389025613289a107e609fc02781a5017a263c14e82a51332210c4ea80ed131602e41de825710e22094527808b012202544c089c10bd605d205ec26507d6013c0fe8187031e0f8c42189dd048e02f20fec3f909be079c13289a104fe068c0d2898b01720ef412b887110da209442f87bf1d52357c07781fd03f249bc2748675066619c44dc8be513ad137e02484df12e11efe13289a1034a262c05c85c31d0517be195888e89bf010402691431371131e17381be81db0fac0c340bd87e6013c31285ef0c2a18444e6822713a2261c0ba8981017a09944d040bd89be09fc0d181a5017a0efc12c887110de2094446895501da131c3df80910aa226641228eae930f013c1328b3090870dec11745fd93a2210c2fe81a51e5917f602781a504e22f0c4d0898b050a0ef405c85fd04b621bc5898955225e27743099080908727440d289cd0bf23b141388bc31342261c4c5828504b621c442191489d8b3b14261901aa10b1ba489b501b9d8a406c72780e5238600dc6dc508186de0df43e7461d8c3a0b02835c6e10a2a002432c8eb09df71b8428b4ee78b221daa76ac6df0e461c6c2c883430edd032e05784f3019623da3bdc01d03461dea3b8c52b141e154c19e86550ee13b0e2ed85830c0a18ca758ceb123393af669087209d6f020c25184989d6724e489c88929d6310d46038516937f46742188583137d3ab612a8b309c8b194c06b4b3785ee) (q (ReplayFast.packedGroup 6 0x12488b47bf80921fd2003c049000d1c360248af68def01245bd46f58092429235fc049210d1aee206863f0c6a12ba354c6e512651a9e0248ca28c3f012487e461d809243fa2fec5ef095a4adc31945ef8a7a150431945ed80922c722e0c6e9057d159e1a382db853a08a213fc6e3242d016610182db04fe01640e2450f8b1a348226fc5450cb205ea263c45f0d062c5c21f4445894623621dfc2e701cd0e8e2cb8132872f19c437a4395844e0a442c18cbe87271dbc559858d0a29078e0f1829703c9099e104826724dd0e4601e826903c20a94673438d8f5a0e1414687ae87171b2426787ce870f16242c7851484ff002413f81e286cf1ba44304207840e0b4a1aec2a30211044632b811086672d7c3e7432786ce2bd2192c32320e216a47d243238b4a168c7d64319806a0c5a186c29700e50c1e1d480a1060e18c40ba4307814224ba174c5ed0f610b5e2d28148834f4afc1378317063e07340d342d1849608ba15ec2450426070a15bc375046d0ad61fb8aec852b1b8c174861c851f0ad441d8290851b14cc77d428b83de285c3558b26850b0cdc4a64259801248ca121c33714362624898420b9242422484885510606432491041fd861a07ee16e82be83f3202445180551a66106a0eac117023a179c0ba41a58aa2290a0d1c6e30581063e332865082c7176c3048632817b09a410581de816309d44f4404f809e025e2d285a920b9013e7d185a31f35012605880970092165c027837d0dda1e545a280bd02c60af41e78235192608da0b1c097031e02f404b80490b2e013c1be86ed0f2a2d141e981fc82c30df493040bd812e013c1be86ed257902c602780970dda01242cb837d03f61e4a04bc049009e2d140d18097016202f40e081a501ce0e241b781d502c605820eac66d0179069602781a30092025c05881c10dde165c28c8a9f017a0c4c188830b0522160c5a281d509720694306840506c62a8411841a58cda06920eac0bd009e0c441858b4504c210141b181a30092025c0588259038306dc7bc85a31ee106de2d48ff6834b30f4364416384e202f20b0c1df0c8208ca05ec0b1012e01240d181a517ee16a47e640b18092165c0278b4513c202c40b080bd079a058c02d92c282c72cc40274161809e0b74058c04f06f601242cb815713c2025c5a281a3034a0d6415d83cd166208d414a83a9080a0c2c7e685a31f89025e0278b45171e025c02782db02c202c419c8c788163025c058804f05b601240d280e7054d058604b83f101620adc1258175009e0b6c02481a5054e039c19d802d022d040601891ae816306dc0fc4097809e2d1404b810101620d8c1b784050b861ebc0248597009e06942f281628163025c058816082c70a4415341618c3e1eb2080c04f168a2e3a04bc04f168a2e3c04b40bd809e01242cb89e106f62d1415d8b31046a0f4402d4097812e013c5a28235046e187c12280bd0809025e0808097009e0b9c027836f168a0d8c202824502c2191c67181c082c3013c1b78b4506c610142e180490b2e069415f82a70a32157418f4101809e2d14058836306de0a32058c237009e0ba437182c1009e02c45a28363045a101414b828481630dbc1e5850e812f013c5a28097048a0924202836f016202f61e582e703a902c605e804e812f013c1218097009e2d142e1840506de2eca04bc0490b2e013c5a281a5051e0a9c377851905220adc2c18633012e13e40588bd3096600c432e81a500920a9c2058b4519c2003a058c04f168a05d414582e70856039c1b7863d052e2e9204bc2b7034a0124153804f012e05d401482e7085602c407381010c79025e02481a502c2025c72889c5094e13fc0b142b7809e01242cb81a5054e1bbc8ee4097834a16a47108799012d0a9e15390210b523e02153c5a30b4a3e22148c6ef0a2d0a3e02481a5205616a47c2428d880a09146718284812f26144e38097133d06e62f085be82c726544b3897e81db17742df404981da013c0dc837d06de0d8c1bd8049168a05f4146840505b6039c19c8163009e06e41b78363168a0a34202804906f60df40be80ed05b6039c19d823304964b6c08b802d01d90a3607682450d7d0a2e01484c685130b6c18680e6850b0ba432d81c081db0a1407642878cd21b2a142c285009e06e41b78049168a0eec138866d0dd20c4c0ef8ba5067e0afa142c271009e06e41b78363168a12e433686c909e230f4202830b03be083c8d14283845a040a0dbc04f06de0d8c5a285c3080a0c2c027836f06c62d142e1840505b606dc13fc64b057d06de027836f06c62d1418c8009036e191c15b8ce1038a08b41018ba4836f2d14027836306de0afc16d81b684bf181c12dc609097106e611b8b13037109661d18358837306e4076425787124b9c1ac41fd80b6286a0fdc3ab25c507e602782db061607520dcc04f03720aec1608647121e11120dcc2e7009d069e1d1919482f30a7c050825282071b3c3668661234502e60a983cd05850256317856a8093012492d8103012a01240278b4506c60dbc0d380b902f206de2e18404834f013c1b78363168a0c3495f8b690809065e06c8aa701b905e604a804f06de0c7c05cc04f06fa05e44d08197077e0ef405c4197812a0ce44c7817913420a0c19d8971032e0cf44eb87d70646013c15a89a506fa012405b81a504ae06dc43489d9111e) (ReplayFast.packedGroup 6 0x7420888fb19122f4c62140b3811a32b42cb80b2808b023465680450b2e024c0218cb507023214059c5a502663292022c409000a49e40468cad093222ec4609103216a02cc6828045007a4a1464740b3811a32b41fd81a1033a0fd431f863507fe0fb4329865b0cb232a46448c9d095e289c11c82410166310a06dc4090dba19bc328404588120234656862d07f618d41f681470cd632c432886e30dc2325c18d85b9103e010c8f48c8e800b011465a80931486036c00286f481b7010c0468cad07ea0fb400489d107060bac48440938b2e16a48e6408f83de0cd2046c3fb034206741fa86f301b60234621802717a602bc17c849d0d762d5c59a8c9d190a146c4e68bdf194902361fa83ed011a318c0418045011e024c1c18b43191202ee00c87f2812702346318045011e020c06d82c516ae25fc64b89cd193a006c50a408f8c5a18d40218a230b7d0236046808f00fe024c64e84a30c39024e046808f00fe036c16289cd194a001c3df88d510f614242cb8043069a0ac464b8b570d6e3212046c08d0342067c00d8013193a30945f784c31941023e0ce819f0a36023c652852516763272047c51b01b60b1437983fb033a0fd40cf8119002200b417c8b570522322403f862d0c6a222411c8a1b0b7d023604781a9011a146c06d86f30c760fec0d0819b033a0fd41ff83ed033e2d0c0168c970126006c0098c9d184a2d6420385390cba2fbc6478ca519420db40368cb10ee216f40a98155069a165c4db4093811e2d0c64b8093190a023406d851b00fe0b1405d8c9d0a721efc652887b0562188c1a688d5241e010a05dc08d0a36232a049c08f1686325c04680db005a146c03f819b033a27442cb8153069a26dc6528539088a3272047c08f00fe322400c80db058a2222048c4a919390236046807f01b60b140488c890032024c3f588191459024e644801900fe08e44444091833a067c0168118811b06740cf80e5184a00840468118811f0904644408d8a36039461280e900fe02dc31683fb03420fd431f83ff07da067c0488bef0a72328426b836d098602ec09a808d011e024c4ca8308811f329460a862d033606440ce8635033e290450c8a830a9a15d4091882917ce20fc471817f0b320f041d98a85150e29ac3c485b8811b022c0ce863f0c6a023404784b514f902ee652862d033a18d464285bb0b4a1adc0468a848123036c28d80e5184a008405b808b058a18b40d0819b033a18fc31a819f193a12c400d84a3083a22844529103130a32144fc82b5144a02440f38a3f00e602ec01b84d714f927e66448b430c46325a4c2c0e5184a01fc18484c316ba3282184c4950b2e274206dca0101b632744fc84a91885036e06d8c630612280464e89f91886006c03f861c81b70c245008a4f193a06840cd89090012008406d8c250976128c00d841d113e424450f89851941293e4fc8c429447066c0ce8152943b115443f4a15869a299a500c02f121127e60138908808b01140198a42808b261402249ef8942218a025c0831695011602289ef0342066c59f8c8f13f20114372804b194230941fd83ff2562402464e923d0442117464e863f0c6a12bc2508b0693f3003452149f38a7214524f7c63f07fe09dc3e086691a75012e31d863f090e4ac42404045994218ec316856b008a216c43d81a103362cfc6588c8f0096420c12a9131046e47a464b404b8342066c59f83fb07da0c7c02540458342066c59f83fb07da0c7c61280450097012c09bc6ed06fa0b0a025ccb1191e0c0c64b404786fa0e22022c8af0342066c59f83fb07da0c7c02281a1033e2804511804b087d011645781a103362cfc1fd83ed063e18b40ce80470baa3214022843d0976036c1d780050f7e005c4e68c9c808f4a7c65240458342066c0ce819f008e27bc50a8a1d008a04dc3df40478342066c0ce804700961efc4f9813713f1290e0d0819b24d528be13b8af2942f07bc0d74a05900e1f8a42ec85d210527b60e790890fcd27a687687f493bb42443ea49d9803a06ca4ebc9a10a1527563df8d3e93a3066c0ce8154939b06740cf8539167510a62148516938f0d3440a49c5802a07b44e0c971036526e65f48015133d26de0ce819f058a281491449b5880e45924d9c0810f7d26b62348bcc934b004c3df49a1800e23524cfc7bf10f516f631685bc92fb001c4be4999894e1bd24cad1030fd5263e3a98a8c93172b344c4c9250fe9261e21e8007116126160d0819b09a64aba09dc1a1033627b409d4981898610f24bfc62d0336067431a815502a60e042dc49718f7e213a15ac19d033e242408c82c50a36251a024c04905690fde02483f692d701245be49678092439a3fbc0490fed256e0248ab692ab01244db494d80922a3a3bac0490ee904f6024813c8eb701243ad493380922d02487c04915b523ee0248a9091eb01245eb48cb80922baa464c04915a5223e0248a2e911b012453048898092425a442c0492525220602492d28f3f01243cf46b780921ada410c049104115ce024857290e301248eb486d809246c23f9c0490fe519e6024867890d701248774869809242a2433c0491809218e02491fc90c301244d9485f809243ca41dc04923151f9e02487e68fc701243f147eb80921faa3f7c0490fdd209602488fa8feb012486247d98092232a3ebc04911e9190e02486428fab)))) (q (q (ReplayFast.packedGroup 6 0x75e00885c304da09bc40c81eb0c9205c400783ff03ae2572651c45b24413286375840b248d016618580589437130c0438a1b0869327631b9184992f021c45788c30f7e004434e4a6980fe039453487e699271bb461e4c8f8cde157c28c85151913114c96786070bb642cc2024c859546468a142c39b0509042630384ed0809018e0319141004e18dc0844c83848a34b41ff4c7d8b221db214bc29707f20fac3204c798c1a2282448c655004a11cc8a9889107de160c2f1860d130a10124dfc4690cca19542af86e708a2113400489ad137e1462414c6571052457a0c7c409031d18ee1e181c7038a0ce431d4c138b1a304a631c4070805291e3348a4698871fd449f8814987b0df4612c2c1139b27341614a1d8a36287260ad10522aa11a45d9c60d1765301e37186590e42101c017859b023a0d24547800e980b1d4c93a87d4939b0cdc4e6823697ef16a437a4bef805a347c0e281c7053a0ffa5f3c10100f2043c43f4afb8ce62bea59bc02d166d2f963e08cfa97af0d141144bcf978a29ae68f8a6a979b334c5ddc0b1046527c622f89f119d92ede0e98bbb15e52ece0178431233a13b42f74ba5880e433a5d1c1e713b12e6e5cd845b24452e6e8558fa6971f34048f38c5c96fb01e403984fd08fd0e961d2811c93eb12a412089f496f711844c74b7982aa2efc0ab4b69804e05945c48d29177e05525afd2530e05263e181898e96b308e44384b578a92492420d40458a2a165c0224113a4b216dc1c0811302ad2d2e11a823306ea0da45934b4587e60fe417c4b43894222325a0c1ef13b12cfe22d84611bad032e00480ca967703dc0574b3589862182593c26107fd2c762d691dc8e031c0447487d88eab14e43aa43f587ea146258bc53924b12c2e9348118960f09c4683881e95ef1a4c08c4aed89461bd2575c5890231032e0b280ca95bf44fc76c49738fe225ca56dc4a710e1185e16092bd00b5180e37691cb04861e6a1eac3d50c2d0b66152833907fd06061cd83c305b102fe30180bf03012a461a282208f5b2a443d64ad387a61f3a567c5a910d12b3632a89ad21d24ab4004834721ca441255bc435161610b22bec66b0af92aae2c28404952b0f0c31d456d881609fe30485b881df15b454a80ee800b001413f4aa7a5ca2bca550c39d153b0ddc1ff48a98dc222a254cc577081e461a23cc47917992a461d58c828c03140c2f8842489bb180426e45958692165230bc61703152a3e02f914289d7007c5bc83a9015d03be27580ee951b13b425a4a878dce157428c43c587360f141ff4a858b461bd2541d0b521da24fc15885090f031bec3c04961801206cc20d82c512c118fe122863f037d29f6296840494d7170c1ff83750fb9299e4ee922090f300242968593070e191c8ce44f38a6e21e21aec4f306b9298600b801b1a8d293e94a87f494870c0c7894a419b5a36dc1678d9a947f3ccc2a88f34946b36f422d8dbe945b368451a8d9e944f117c230902c944b277421e4a238faa42443ba848d0879286e24e8860943313242024a158ab610124f6c1ed002a27b2508c01d23fd28061ce815693f3128471b4293869a1e4a077c29301dd22e601785391171274658c879b06f62cc416e89cd846a0f2c02d43fd8ce60ff49678607080926fe30385db0a5a132c202857522a108363058611044d0826104820d07fd26de3728a9c930b13b423a843088931454224851892ff1b8429b88b892cb0fc419f81d492a3168c434492f88b61052484c0870986300a45cc8b90a2923ee86c81ce91c713bc27d91c491970b0c15f917507360ffa14ac1f50d0d001600282949173001475841a7800a069a058c0050161228600289be8bdf00142f745fd800a17f243cc00520d5090e002824282c700140b1483f800a3b0a142c005050920a60028c7c903300144b246b1800a1ac2408c00511711fee0028ba28997001426547e1800a1fea39ec0050e79073600281cc8fbf00145c7424f800a093a3eec00521411f6e002915a8f47001495f478b800a301a310c0050c411aee0028a108c8300145d2463f800a338a31dc005173518d60028ce08b9700142e5405b800a016a30cc0050c3118ce00287e08c5b00143ef45bd800a1f722ccc0050fb515d6002878a896300143204405800a18ca1ffc00508090fee00285db0c8a18cc0b186070e9e0684226833d0d1e4bb21fac0050c8a114c30392cf0a2a252c3d1437fa3961bb41bf82fb22e21e521f6c5510bed0f0620e83b3a1361f62082c105125e2b3a1b6c8110ba50506203865902810cd6338911c8613130c8e442b58cca448a0d0c66f0e89067e32e8bb6833b199486f419b8b4612620c8c40710f1044601181108277116c30f41238a921c32059c7c10ad5024e377853b05d61c8a048cbc700f502362d18042808b146c46c4043932a1262002c043011a32b42a2808d195a1964002849d1715010e0218c4301220012021c005093a49f2002c00518c601146508043196a024c37b4043811a32b431686350166325c5ab837d008616ec074c2eb0f7902ce0cd819d016603a40a98c8481d302cc021804519420014631862d0c6a04d455580e90b7502ce0028c63008a3284261862d0c7e135c31a8381190a2aac00880b301d216ec09d8bcf045a254425a40e9800a318c0228ca1011a32b40d0819d0bee1ca42a485f3193a) (q (ReplayFast.packedGroup 6 0x262439941e3807a078c32388cb23320afa193c32715ce0c2c1ff427f87ca054c0ac85e104fd45c625d844ca2d70c0c544475986061d628afc4670aae1142502ca0500a9456e1518196a2b3021c8a8c0891d2d453e4428a5880eb162403a41e583ca294451883eb063545362a4929094b7191c52d8508a26b0b3c495c3030d090eb60f281e312561c5489a42e9875a0ba20a2c3030289452e00a8d78a29300646fd513fa22e17fc4274bfb90a22fea89ec30303de05160a290d2a26b09b41ff5133893a2f7a897c5a321d544ae018865d021e0bb48a1919c9327264c08f40f1894247fc20c851b08aa03c2894c2cf222d0d9e1b383132037406c161512388be07d4477833090031b5c40050b3896612d48d185e322d52d8e3068b6287fb176c85983fc96d300bc8e048f7805e05945b481550c52185447b844d056a4562890c083094624ca88ec2f111a1446e22d892f249610fa88bc1f7220300540d94be7804a2f9a57cc3eb15f118062b786009d7b177c3d843fb8c8e0fea3b8c4070ee114fe29f8ebc92db11744b641138b6e044a5f2c66917c92fde0448bf69907021c59a4a69810e257213dc66d04f527d600d89f4946b004c5344a278492320a31fc3f90c7d1d5e5138a34834f0f2c0d345fd804e17f239ec6c50e790e66374875682bf0e640af4bb388d62eca0c9c08903252e9e0448ba6980f151460343fd807a0ff205cc37101710e463368390903300b440c50cb867e432a3b3c0270ecd3bee29b8efa94c300745304a8d8bba2a3287fc01d083543f633591f889bf0bac26f40ed8c0e03b205ec66701790af601182bc9733008c5cc44e58ca6139254ac3391529426626990988f0f0e843c341098bba0422586c66f16192f0e13e8bc2928f00744a34705802a1c123f0c46d0fc120662e18818a1f31d7c36e86530e360e9c272424f8e96183c3a3419f87fe093c10a819e930b19944c250f38e9e1d1c356908b0c22161c20250f184823392046c4a701060232877c60d0c1e1b3a875c9e90a153146306860f0d8d13c627886ce95d7160c5754b5198a21f6a300c5c70c0117665a881b08b432d14383415f8b4217640af4a3f860628fa874cf5906063cd2873c58b0239439677f83031e191c262668708a1c71efc94548db8c5a469a44ac8db112943663c986090f1d432e14e919a93cb053c5e0496f93ca03bc4b750c98bba181420250c59ea2130c7484c11a11e373c0f78dae81e3302460880f0a18719bc2af844ca17f45cc32150b99d8e429e2d984048277006c09d4fc988fa454c638821b214d2bde302856b0c5e16fa30bc04704861ef218ac37b1662185c11a430f862a0c3c1ff499395ee145216fc0211325068e16f82e507fd046e17581a3115214ec099811b0fe23f24858c5e124c9134601d866f09a121ce167887317d142ae3738518a1532e2c88584ef0bdd429e087807aa1430ffc1278213842606fa5a4c01b1c1a005c6ba88a125663a0c00084a1166a2d2479248a1a142102c79384071e4625542058f27080e3c8c450890f1dfd228685087d9104a430443e88a11c1a429604187f29143102c20388a10a3627ac16282eb05ee3c8495d8f10a143101c7918649003600747068b851e21427e17b90d4944b117c512509d8dd227424b6cc5d002e25b284cc03b2475425e1bd82baa12700cc07981969a430bec6904acd807a19cc0f040eb854203aa3b3c16501591a6e33284690caa1a6c3b387610b1a2b323d3c7a709693b565518ed492c3005c40390c1213601540908960930b11a44c24bd98b461bda4bfc40b23f5201632c897e8227102c089838115e6003c0ac80d3100924de406909b013a10740ad92c48ba7090425385d2900b0f445ec47d3801a19341e18936877b1f4c40240bf877a02fa847cd9f1fbe07d47e0508d8fa6460254cc4e10b9e2a62450d22b1e4d18e616787d911d21bfa09cc7d3076a18e409c47878f0e0e123c5c78b0c0a00ac25588a0a10f421c15f508b8c5218dc2b24ee781061bd23b5d09309290a96773876b0a5a4672110c6a1054a0882843d01b071141ae0908b0a8acf0bdc3f28b370ace1c821fac64707e9406e0f181e523320f127fbc65511713f2e1718326946705945194fc98a1a053c08d4ec78a32145c762c55b1d8714c42024cd18942334424c4eb1805e1974173863b057d3abe3708e508cfb1b8433e4e518cb222e2722d11b093136de322864b0e412fd63cb90ed216a1b943e086a90f1e165c1a68bf50a1131e63238b5788b62d5c85c49858caa114422789850caa31e260ac03d0caa305269fc4f7114134ee37788b89a6b1bac45c44298cb214dc370842d0852467221dc45d002e10ec24d85490b2e106c28d8512915718445df42d7a33a06563238514832706540c982d6818306640c980c111561102699c1e7020128662678a18976700dc9488bb3089d34b62f184049a430b148d64d078bce151a67dc2eb235933de292875a90cb1544590844125361be44324ce780b20b9c16082bf0e0e170c31e47a18f420be2671c01d19c5075e00e81d719c7005c6b94279807209e2670c3db110532fe30285be996b0f0c1e6815295f30f141e8815284f709ec57c83cf03c931262048c489963116c5124cad85e60ffa654c0170036350a652c67104060c3c0ef41d7802e006c6a18ab50496075a4aec4a11669) (ReplayFast.packedGroup 6 0x276641287d9253a2144473851b14ba276296cc40912e94b5e32188af1a031544680407185ee166c03892c086531e6415890f50dfe0d441408328a1eb21c43cc849d21ea1c0a969c65d0dba0bdc2a284e50acd4b3e23e859aa58f07b441283e110a20bec88b82c50b814b1621982b0986f101c4f34a1d8062197461b8a1c989f154422f8c4f215d4b06018854502392876018865d00da287491044c78aa2131a93ec02f09be0bac2a2927ca57f152423952bd8ea24a1a8d9c55123652fae25483c097ab2fac5ea4d2183da1f543ec90892182074469091f293971b9c32b89caa55300b495450ff88ba43fa95dc65d1a754ae637392b0a50f4244844843f250e0742501c6530dc2280a95ac2fb19f5177e2af855b0aae196429b85df22ae101269bcd3707fd4aa617392a8929f102c4a752af8abe22a2843c6ef210d1ac601e802d0d614aae2348b68a553039c31d8358a3f31b9c8fc52a38ca6063a94fc407141d48ee70f92b31b0d0a362d5828c88df00dc2028a1908de48ea94dd1ab00763a545938d871ee619547b68017010e12840224caf897632ba928c47b24a14a5e01284070c8622bc49890951d29163633487c10a5616345684cdb99b6275a696c4ed1a594a562d18ee6955718145555191a322190a949c4c31d4944362d185a91f1d02ae22f910d015501163738044a5232a0c460849aa27326b424e851b093244e467747018a4a1c02568c74515a21d3a93bd27723bd4a3e6d98de103de368a940c02b01692dfe1ad82b0888f00bc29c8195085e11ac01792810a72156c217843508ca110c22386471d8e2dfc2024195805e14e40ca843487fb1bbc1fe520d8c524832946c64b0d954a062968467085a10bc004894aa42b48541af4db78cba2e125ffc65d183101a63d785130a2a16cc325864722ae101403492b685af00bc29c82d694fb178c53e49018c9636dc940871a8f5f17742f18512877313e448043a787721ebc1d38bfea5171e647775281874e1eba93ec595023949e629c8512a4ef0024882447f89ea11fa93ac27103bd49c62eb920a9d87160c761526f8c8a192c45c526b8caa34ea8aec65d24353bee29c915c96ff178438545df8cb21b845bf85df1df54576012846b24be457421789150c8e250a934c6592435499629c861b23161012256c531095949865c284b4a2af11948ce842d0012455a92fc465006e4574966864522af13b48ab49499292047a928c4770809490e1e98236885311a4214523d88d2166a91bc0271a5148ce9728236a46319948b651dd8dd616ac8ee522b977e08da912c86721a2299a911c65d1a694636462918c808b157c0228128a43b0f8c879521b8dce22e21fec6730a2a0ff428c51f98ce204a42af83fd0a291d0600a8740a11f11ac2cd4c119822423c8fc81f7202548667918d7903ea3d0a385c11f0e16046290bc01b002e3502684c6971a11483e161839b057d2d4e00e8b52a3ef195c5c24caf815632bc8fb520d8c4e1814244844ca417342c56987cf0d960fac9175207a40e00640098d9ea40f38dc00a8d4ca3fb007400b8da2a3f307b484751f783ea1a02385c3410e1547ce0f689d8a3df38fc2928e36a3d31f1420251e78cd20f92604c0ef0d650806100820307fd13ae07984ea94bf139452f8c08a3b3128435a51d79eca14947ad51d59e9e14947a551d186de0ffa4cbc55112611a3e34789969897405c2d19010958f191c62543c584c609cc02d83c5046908361068ac6a31302240438df28c27191436486cb0c261f3a593c037235503e61ff87a301f1084e0118245042503e601980f9032d0c9e29d832684c316a462141e18c8a00d48c4831104c2078410484b18c8e0d8c2584261806a462418583110c8e2c9c1608261239b0d8c1ff4ce789423842593c03523120c2c18882e3164d278e323864524e60b9c4f1822d05811c160168ce687fb00f41fe468791ce430423081f70e0a1a1a8e5c7d9104a43043fc89d9238f074416282fb01cd2676292899ca373191c45788a3237210fa263c1f7098d470604387be9a072fac68151b98a92492487f51ad804246b24c3c4c3010e261a8dbc645110d321e3248787804622da19ec45521310c9e32385170ca60b043c3833c8347068c1934a11942212846434c0785d6301a8d9c45d1841465e1bd925a9a2b154432188d3232d0e5e1898397210a003440f438b953e345216cc64507fe0e4413481e105b20e2a1cbc2710c8e0c4c1cb85c105860cfc1b786409a2b3454229436585c60d928d8c4c3165d46be0178539143546b63249094a357157c1fa51a988ba261a8d2c01d0ee9467e28184949bef213c42d87ba94eb29d458f474192e233921c9c0271bed0c56323895706290cf6377851501ce1c7c19e8741072510562508643114610528cdc647233300748c7c7eb000e440c8c6c8a524a9462e01584ab085d462632386452037406c15f51858b1243228c0c4f9219145fe20491b2820f01ac1a281070c6e4502052c0a5241945f61a0805aa2b70ce419f80e68b0b16142b24b6b87d6456a59fcdd71fce19748268b6b167e259a104c20924dd45de323833b06820afa4a7c65b129d032e0658bd0937b11844de50cba1960afa258c23109620b028bac36f03fa0ffa8b9c0dd01be0024563814d015d262632c8655140e18dc3b841e38c8a0c4c0f148cb8ea6))) (q (ReplayFast.packedGroup 6 0x43b44618eb716460b541c74b238b46190c4618eb70fea43b43ec909b21822c8c1c7c38f006e2e3422a8cc389422c4216ad0c103da0b5492686871f212e3698b8450964701040f692e31a4247cc11282fb16370b1415d834d149e1cac3978b23171a2c6a531c01d1f721f64250888f2136331c5314b018946020c5804cc1a62a168c3fa90ed0c86230c75b9319105a0e3e6a2802712d634a40438d5c85ab07b497191f319ca49344ff82ff060a0e3c16a8281198633048bd531988e64c5e2a49288a57f23d494492bf1b294c563ea8777211214945ae8fbd1b3234840f6924d1f2d4c265ae8d98a2a3011c07785011ef207048a88f6f24f715448975151894225ac77380871c3e48dc74a40ef81de3c325acc45b003a2d06511888c855b1f6484d888f1a1a38849888d8881df03bc7c0840b09420ab47bf86431146230c62e83091b122dbc74b433d88164acc97f8e20855b011c7b48f8916b20cf47bd84a1003a20943ec864310fa426c4618b1108aa2d043708f85059e0ab44384b41968249525accf69067a43947bd433d8dde128400e87d90c86426c4618b11067a49525a0c08721324542077c0ef1e0e011c77e8b4124f60bec98492f316b14c2637787d525c64bfc8448945196e0f8400f81ef1c554bf69598ea09683011c77e8b4124f7472418e520388164bd40439254a3931ddc28d82911c632bdc5944b4185f60c7432188c325c62d041f784bb0eee24744234b418dde190c46187d921360074250877724aa146c04382911aba165c93d920294c736649888e308d673dbc6f991c881df1acc7838efd14c61f54321908911862d049878b811f4e03bc6f9c4a106112d0632188c3104a214420580e70dde0b1497f8b4123e638ac7d38d93256612841848ea094c7298c97e8b598c863e4418192e31b2600dc65b8b39003e4c22531c82510a2039c37782c525fe2d048f98e2b2622364a4a2cb811b251ace0238f0714c6251400e86750c864c548e080ef8faa42246f987d9120a2094409840b003a2d64251808304821acc077809a9be707b49268f8d172b11744b34945803a190c98a91c10fb2241484d87d521124c3c9718b950c8e12841f090831622079c12a845504661a7c11c8944972b4bfc6f9803b08164bfc5ca8bd11a894c56321882510a2007407382c523e647043779313a5fe102c5ac4df39be63574988c01f196d2d6673f8e09256635c2531cf711ef220943ec86430ff2426c4618a631ede128418493131ed60c0c841825526221b841198b591ee94c467b891c99ede128462e8d871d2a102c98891c921294c4e74a8f6f094231746c3803308161bbc00793112393004470f808324a9298e32188c30942298c74a8087239212ec1f786bf1b0d298e205803b001e2f44531408f91de3e440478f8ca40734a401d8011199a480a988cf6f1d2a12849598c5d1b0d4c3e1818f00a61b07bc121c2fb07c1011e1218046a3c7478c118424384860c72983c4610c3d4bfe2518ee724a6158a97ace9d1b1e4acc71352f18946020c09d42438dda090a975c52512a9090e1be82430581298e00890a51c3d247628d85970521011e0238f0c8923194c3e84047a5d63bfc0238491135224747ce81ef07c20c0c97a491d826e4bc453186df0aa21f543fa8573124243b448e8f90a5e304dc98649a99eda3dcc7b785f78aa215ca248c0470bee04dc4d48f991f16154418186850faa1fd41f081ad212243b43ba8491088126a64d48a63803a4bc24d4c6df22da26a42a887d50fea2484876891d1e0126a60058f8d09421ddc181868521ba26a428d82c5069a047c5e082348bef3db47b7855109421f543fa8b8f0bee24848768d871d2a008409b90951ed6193c48ec30314c62472023d30725fe3e747b68f9b03de011c98151b988b646e452c530d9f4e4bdc7c65309810638aa983d2ff1eda3e6c20580471f160c0c412887d22da434c7cf52ffa60e04dc984801d0faa1f6432190892136230c986830325fd4c367c68f8f0dd6128492a8c5d0612020c985cd8b1d324acc711530988163e947c784a106061f644d483e10c86426c25981e703da230c5888d910612115403b8e9ea60f04dc7b5930586061f5484492ffa106095421990dca5d74bac97f8fa11f6e1f6484d8d0d16ba365a97fd2ff1f063df43ec909b1a1a2d746c45303a5ce3e2a980cbd11c494bfe77e81371e124bf697b8f00a5f73e443ff8fb4a5f33ebc7c792f786064bce0f783e0a5df0c0c16781ef10994bae97592ef25e63ddc7d087791f754bce97592f31f3e3db47be87f5216a1ffc97ac1371f154bce97592ef25e64bd43bc8f84a5eb007409b92f18ef24bc47c952f39eea14943fa8643082a43b424784550a0e217c2a49170a5e3190c86e834d24b6470475152efa5d63c0c77e801d094204dc9778f811ef63e1437590e521a621ec43e88a3231a2c4419ec087067a4542977c7770fb2190c3ea851b2182426c461908925de230c250803707de2c0425d8083092632dc2cb801f1c521bac28b52efa5de3ec46c88f8f059e47ca977c4a11622115400e86eb0a2e49542cb8087108e1eec6ae84bb0076480a976cb5d1b214bae204916ca5d307b4973c30307c14b8e0f683e0a5bb19b435241e3880e078a912c551005e489252ec55124490cd63e5874683470dcc0d141e383c60cd21b3c6e906cd) (q (ReplayFast.packedGroup 6 0x138e27189471ee23ebc00e86431686228c7d28d0d25d9251e2718429008e3bf461f86e7128e255e250801d0816190c97f8b431146230c7158c5d06124bf46c949478dce102c7d38947226d138e2718f068e631b14388895707fd138e214804709c61cc42508f050c86228c4618c5d06121b9c98947318abe1b9c22484d10e61138e37386b30dce138c2af80870892134474a4c3f8abe1b9c09484490a2a3224931803724192fe600388a4885310a47814b1b80324c02214cefd08522c6c7848bb5803a2d0c7824b1b88523bf458d8b8d803a2c8e3ea8bf90fb12c6e3ea87d9211243043dd8b5d1b2510a602384291dfa2c6c00e92eb1e152c6e3af801d0dca255428d84e521f20bc43e080b10e8e291c11b86d705092b0e043808314bf076c8c44907843e01ca44bcd3900ed1cb6975872c8dfb1d4437e472d81e23dd2214c4290e5a3e6c7b88faf003a225c7d2848d88b62fec52c88b1114a1efc21e848d03b1225e7d784a1003a1fcc0438bfb1d3e229466690988e5b10a4023840b1dfa1cb43e889071f32197c44b87f30032005409988a91c4a36342cb854925662b0c74d48978f82021c0418e9b112e3892508c255148d241e02384291dfa1cb43e8801d120e46e44a3c01d0816466c043808314b24bd44518d0c920f1f048cd808701063a84715889784ee1b143678a47099a468a396c04708521f44372855f0a2a197c387c70f0a5510a6214872d1f363dc47d88c9315523e3a3cbc6e518791cb621480470e5a1e5c3e88f030816128444b86170f82466c0438083120e2aa474c930b04ee490451b4907810612845ed8e2d04ee4acc3678d95097628da44bc6e51f52185c7c682cf003a4a14321882525fe440c451885123e6480a3cbc04708521cb42af84730fa246ac01d86170e6236347cf8e9b1f1607b400a80870edf0b3c4e04731803a1284022872f810e39fa396c6750dca3db43e8929b0d671f64321909b11861aca271c4a10abe11cc02280171b0d10a602386e50ebe10a47cd8f71003a115c11c823304aa138c844908305f6225a271c89f120e03c222bc4a1003a297c28d8a11128e1e5c1628c3e8853011c16ac6530816401a0d2c4690fea1d6c876851b171a00244d64047808e3bfa06bd0bf0dea15242cb9278808f3c3416a80471dfa035c21481a50e5a209443e84e308ae209443e92fb0fea43b43978f010ffe2c8c7d4472f8e5e1ffc944914d1b291cbe017840723b6362a396c82510fa138c29084571b2a1ffc6c544e39f2e1ffc7de41a5834a138c397859b08aa3c240f788250fb21fd43fc88e721da0744341872d25111cbe7cb8fad1f72082c3ea44e38cb22ecc22b8d9325ee362a22bd30f25c5069691e84570349137e4698cee88af44bc2a884570a42363a22bc59b08aa4b8c53383031f1906967d681a5259e36620d2cf9703da069422a859a88530b5406b8efd008e10a426f84e31e1e115c3ea89210fb2239c4ff82551e123c2c782867f0ea62cbc2a886d10e6212ec3d986cc88af1fd487681ef08ae3e9a271c04705aa035c27193090fea43b46b8846b88d600dc5c644e39dfa10a402382d501ae137c0208225002a07b4280817d1e1e20942d192e310a20bec58d81b289bf1b8c32c802f0a8a49f426f82eb0a7e44743b7442981ae3bf416a80470852138c39785a30fea43b42908d8f005e1412290c52122a514162a890bf222a1412397cd991f5a009432a8a5c89c707b400a8f0f104a4b8c42881b3058a0bec3fa90ed0b460aec1a68a4f0e5e4a22214c891105a35c206bcefd008e10a406b84e3008e0b547838b418a6e267637785391c62449a29bc6ef088e14e489389431652156c2df40d7808e3bf421480d725f23abc02340d78cb2101c06b4429885214dc4ce8fb1226a3e3a4cec99d16d211f46b8499d83da00540178b690a721154412880b10a2015467581b28a6f26747c792e9259e3642214d26b1e0d03b6234865509e614dc214915501da10b2591c551041623349444ac98606298e0fa83e08d374ab4564869b237d26763708ff685ab0b54786493587c20bec09b42d585aa3bf402386a51926138e4ce81ef09c624d24cec99d1f69100671580190801267689a8f90926b3ed497b8f9291d73ea437b8ea28bbf009420391da85ab3c3402386551dfa0b5447589350bbe00948a9851b222226743fa90b50ffe29747c649b5a12a3a624cec7f71f51177e2ef89358caa26d2475c89108d2166c2efd11111d6177c89a8d8a91d736549748f92908f209442881ed002a4b8c2f9cbb50365177e0f684e3828a3c0216ac655080e0a9c4da8fb10fea42d48a287ff1f1d0a9e32a8d3481df177c2f940479e06011c07782a71eee0b542718faa8ebb116c5a044e39f7e116632188c30fea43b43ec909b0b4612844238b1108724a2216ac01d1f7e168c32188c31d6e38bc01391c11a523a92153c04701de140416a8f89054e49ec7bf864311863adc71080271a523a5c1c7c08712d50b568a8804701de0b541c7845909c5148628d875a89c73ee47d681ef08b615444ce81a509c63ef495a8f96871f0e3c22cd27b1e09115e2a89288871f3eb42a88cd719aa19d43ea8a672122248422c8457088213043bb85250a423ef485b88eb0ca61d4449a928705fe1d7216ad151008e03bc280817d1982298c2d187d9104a1fd4321909b0ff2) (ReplayFast.packedGroup 6 0xbec0718063109a25b41628a551a89134600e840b231e021c0418b9526150e8e00e840b231e021c0418e9d19b2389a156c04701e20ab42688f9d06260e8c7c546b3803200547128d2f1b19180638691cf19990e8e7b6840b23f23e646238a3d1d36021c30082cf07463e7a300cf6d227e363401a8b1b0f7e46da268c0f10816011c6238c1f23f21f0413884b909a2291a156c2ad008e100400e86e70816311c51e91f90c0217065a185c0855b011c200840b0dce311c60f86530559134656386d509ad0ab600e82ac86270c4c09b44018dce47e435940f1808e03c42008f9b1ee23ebc00e84d116863e92268c03d1706134242ac7f5104a42d4428885488033c0c49a80f1008e3bf452d91c90c86228c200888f006a2e6c661488f904a214432188c3114600744478d0d16863e3490186e11221100632188c31146102c7c88fa70942255c58883090dc22e6c7508fb525660b3c2004a5b808e03c449a8a39807a2c1c600881f04e20f7c684838b0d9124467d482cf17463002258c311061600f41388c0109620b62237c02705c605c4488846f0e0d268617d8b9c926b1bac07880470fa228f432f8efd126a268474d8f9907470e8c37b49a1803a255c300494592ae3e9a49ac7d10cbe185c146803d12960fd444fc55b007a09c423781e48b831704750480394320e42193c2eb064d1e5e8948d708eab2dac51840f19e06018407880471e0a190c45188c309422c44184827104fa305c913472d8dc24a8a387cc4d0fa9180674e85c1810e463a271d1c10c850ab697f86431146230c156925489a33a7c24fc08705d32ce432142ad810e297a078c0471eda01847b786431146230c2508c5d0612361c1088e9480c32044023c0611dfd01160308f69055a01840788047008a3da47be82e91efe11647c443578d8a0ffa174cf890b463e0c00e840918ce3e1459e82e90946021c74b8c5b1c410ba629289a0808b01847b48f7d003a03c40238f81008a3dfc20582e9010e020c74b8e2125662e546c442e98dce4662022c4a10dce157c224804509a2021c74b40f180c23da465e8cbb008e1c9c07882e906ae101c8b386a51f0a138c7bf87f50c86209485a90ed11fa22bc42887971ef60b3c5f49129069a362452d8025212a3a5c64186f71262127c30044e38d4a3e143cb8f7b059e138c04380831d2e330471044e3880e44fc2718d8886af01847b480f1055b3df400e82ad16863dfa156c2ad1ef90ba60308f6901e2011c3728f8108160ba43528f8506ae3dfc30b8f7b0fb243048948d89004a425474b84918dee10a62cb912686af1b943aa42e980c23da40788675008e1b947be87d10cbe12849578f7f08b6076444f9091087e15240d2c70f0a2903c60308f83008e3da46498f7b05d200741ab80f103490d5e00e8f8109222af47c242e988523df20d2d2eb1f0906062038659028d018617481a500c20d5c2e081811dfa3c240f787d921821cb4785862b103a0d3411c8ba913fd1cb67cb8f8d1f26168c37b8c4314723a622e0c0470302170477e81ef0faa3c140e7d08921221f040e881cf05f609542a98aa50d9d17060d28f088303060477e8407105a35c4271c02523b50d5e0c08407008e1964401406185d206940c08407008e0d5c01284e30f2e1f543ec9089218242543968efd03de4a840e8825505f601842e0472d9f4e3ee45ec8ea089c706042ef8357808e1ba417481a503023bf41ab927d09c61f5484492c71b3225142d182fb03fa0b0c3968c6a89c707bc49a43579b261ba442342e99e0e138c0c0804705d206e478286e706ad06e6373802f0a72449c28a89930aba06e22f6c75f22510ba602381a503020ba43738539224e14542d885ab0ab24944966810917c90ba60c080470bda0ba23afc85110490ba629c86e70a2a145c2ac862d0f82238c37385150ab2157428b802f13260ba43c79265216117b602392690301138e78381a50302011c27184bd81de157c37381290a2a14b425e926289c7060402386e7034a03bc2af81af8b1a1452030c2c500c206ba25ec60915a10d5e3ea90910a72449c28a85490aba10fc2df845512864b321a8d0af1b0d0ca60198bec834b1d7c0c08655008e138c2148efd186e06947808f0f0fb214843ad87f511d2146c85a90ed251215bc78582cf0c56148c869835106ae0bf4194854d097a1274216843508aa004451144bd8fb243042d18a850bda000425e81b303da07a46158c2911310ca63fa90b521a60b3c32a86751992363c866802f065133364ca849a998300ac69441a5834a3c3a5dac03b13091d7e0c0804725723c1a271c04703021ba409f44298caa101c8b341819e06138c21481810ebe3c3c6608bb508b23e9a660c5a3003a190c4618eb72382382491b8e7e8ebf14040e08f730fb2426c4b58d0d0002361c5a18b5d1edd1cb61a687b3149d06060c08f02866b07b488041818852138c023872d1982060466b85a311ea3c2a0c0c75f0dba00744aa851b21f2139417880b1046e060419a838299831cb400e80f1199a168c66088f519a9330600e80f1199a168c3748cc081e300743ec909b120a03c266bc01d1999335622c8fa8999b4bac7de49a1934233ba660c643108e234c95f472d8a0207044b587d70c86000447c88a30e59138e2718f0299131b9c205855f02522ca4224926324ba18a44a3c3fb226d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c023866b1ede3ddc13c864d0c9619140318cb10c861f5426188af1146448c74a82112475131e3358046812719b404944319b12443c74b44299a5e363a1aec8b91f41023e7ca808f0fa909e602381e30c9619141ae866b04f2192c4a2427984f249bc7b642798cd23dcc3358f6f0c9609e4201c66d1ed109e67bb87d91962190c3ea909b098622bc8918e951b0e09dc13c44018cda19ac7bf438593b23ea21aec8b91f390cf622d864b0c861dec457851b130214542a490af0cda362419e8e968627497c3194279996212ec8568e1f0423128c88d41e38cc2011a07dc64b1879024e45c8f7c80df024c099812707420e12032c0831c49018e45c8f6c80c3277450f4047808e018c203806f01f60184032839702823c04201821080cb00e413c8a0d0b3a09bc5b5819714620194698406180c2078c189804703823dbc13e86f71d29078e037831300c6011c63181b881f701bc1898063080e011c631865503c603ec60a827d028e3bf41ae84291cfe021c26189511b3210047de442984fa36447d88e9f010e100655d89b886bb363c1ae8e9c83c7018c0238c6300de0c4c07d840103c60e5c13e8d8b1f2e3e3474c8015221a021c2618ccc83c700f48b1898522aa078c2a4802b09763e5c7c78c030106388a200c3971ed503ee0318655243601be07d806f008e100401a8d108803011c189806f055203ec1388c41046e0e0c1f483eb078608ac0ef43ad810e130c200435d810e099a07dc35d01f6018c32a804700de0aa47828643115e230c1d6831b84e2207c5288ce906350eb6004869d1cfd0d76023806f0b3a2c2410782a91a4e0c6a07dc063182a011a037c063008e0eb4214806f04fa0d72037c429075a018c02384d1098e00e42ce8a3d161209bc1888b6b032e28c4032806f01e603ec218921f233913461898429133a018a214c3ad008e0c4c51c43ad808e018c18988110caa0eb42148f971f2a3e3474c91b1235e3e3a214c429098f3c1478687d5212239fc49885511e0d10a69358062875b09f4023432386221902189c0470646018c18986e5256229140308efd0d4a0d742bd8a7286bb101c7c68e991f22320c25387d51c4642440158981116e117c6c5432380c23bf403186a5008e131c15484290646346c1ae80351e12170473f82cf010e44fc6b8435d898e101c35282a91a360d7416788550d0a006400a82fb1c120eb4268435d9f763ec47d48ea30aa219e400c8bd11c590c8e26386a5183e318c2e082cf0caa0c8c004835d1d4a365c043801513721ace599888886bb0d7474f8a5d1d390c8e63185c1059e1acc167865518c60c8c1aec0870c860d7464b8fa48d673a946cb80870d650c8e1918d5c8beb22bc461869c8b833eec7d88fa91d4636542a885c08853011c0318efd00c2131c3e88a3d0dd6437c35284290af700d4108cf0904222094428879684232f6c10844298fa228f437584c70d4a10a41678a210d0910a621488ea898f1a942bd8c931f1a3e547c98f8f0aa217d47c88753098e362c01a827d103e3a6417d84c3164117d62a88c63183e362c74c85c1802a19e22bdc5010dd61f4451e86170af612447c645ab8f6e2eca2bdce9f0c2e3a62268cd9517a20b3c6a2801910a9100632c85450b362e2c22a849d11790fb637285390a2a449c2ae85590b5618b4928918a871f15444eb4367a342190a1aec35d00221fca1aec7f3002a29746c74323802a2152133c0150fe5084632185ff1b29062e87e8ec50c65018e781804700c6007413e872f0fe5038e58988dd0705018e03184370422011c52280e280c7018c108804704ce062c1918a45071e3a720c5c04704223bf40c58409007a17042bd418b807a0d9c2048279161a1674698826f0316065c070806517a20d72133cefd00c60844023831304ce29141d18e9c84cf291401e82670812007446383ed22da10021f6c03d14e5099e00e84d11d310846023806310560fb41088fa10c8622bc4cb8e9b161209bc2ce8b2b152a08ca108c211008e099c7df85a3003a09f47529293010e3332133c01d0aa249ec33c827d1d4d084600e804704222d0c7db8c1f09c63a92108c01d04ce154432188af11a634044cb87f712b6142c28d85970a22084413e8ea08423084460f85f51d45144622d888d091614422fac6df003a194c8b6800d22de215416287210e461da43d485f50fa60ffa133c5510c8622bc680899712b63c2c73f8d7104ce068a108ce990422362a1f6c82b00c6011c7b68f7707da49ec7bc43ed8aa212841f68b8f1d2a361c595826f06ee0dac104482b80c23c123aac4a31dcd1ace00a85ff110d17060418bd1231115ee01e82e888032f6c4f740f180364baa031c0f100c63e6c02384011ee1134604389ee8803291474f83a3810e2bf2156c9950611018e07880470816018c7b682ad0c861acc3df91c101063a6c712803904f209bc2ce90930ea90ab615680631f46011c0788f6d23f23e641cb8f8b0dce102c89b827104fa194c60b8e9b1f3e363404384c30bfe0b3c3cc8015199a247c5af4063855a011c07880631dfa0e8c00e86e704fa17021d1c6e7187e3e9c00e87d90c864bfc84d88c31a1a480a071cf6f14d23a52031c0f1008e0e5c8fc86e7081610041d184d115fa020c2508063226e194c5614063803a00e413c882b1a6209bc2ce8b090af60fcc60b819703ce) (q (ReplayFast.packedGroup 6 0x152439b4523a5e63d0a1f6c149026e0a2c00c801d117a148c2ef8f5107da384a291c6eb1e7e3d1c01b8c8e85ab2f4470842938032007429193050dd63fdc8ee8f471c220b547a286f70e2a18ac2cb87b1052517663fc887d0eb1148e00e8b5d0c010a2e09b81490dd6148c2ec8679130e152422a851511520b5c36c828b0b1a3d1a145c6eb0cf2152428a828b0b1a3d7a36cc0850fce42243f790b50606434c5c08f5c8bb305242918b5d229e3d32291c5230bb118063758ff71e7d17663758ff716ba0214375918f1e7d112e19f807a826f02140a486eb026e10dc22580210986176400e80190c021b642a48f310a72449c1f68597237a1cde24e876a8db31bac28a85391e6118062488e528bb3052409b852389860214300428b83de130c22d828b0bb2260228fd25123d504de0a4840b026e00448ed86171e650c4e29c8312826f2d7409b444b8c2e05221f7c3f3168a075209bc3ef029204dc8a7903a826f1ef409b837d010a1f9c844873687df05243758ff70292112c1f784730aae477450c444b829202143758617231e40b20a4c44b02923a2a1a7d0071de10526225893502920d3a26ec551035a24e21a7c0151ab505264c4844b126a00440008a55086e05242d288cd104a1bd443588690ff221f424e851b09761d6421a92cd0db243120a4c019003a00042d28c6d18de297c76e862b0dea2094435886906aa0d3c26c88390a46147c260891b09ba052252fcc6d18de296e379894894ab112c529cb5d1d1126262258c931d09252637a88690faa21ac26c84c12122173c54c843f0a96461a23bc60d22fd112e49a8015089611dc6be447b992e190a23bc949089624d400c801100022624506843714b6385423b8a551eb111de2038bd1086e04d41818ad914a619642cd854508ee11ec02f8ab71782046252dc725093a2cd2529d1351ead28c62a48484941b2d747a54989803a3d024a4c44b19263cd2225c44b112b169437b4771807e2f42242c407141e06043b88c9d1311112e49a801119262254204866b141a1a945108949196e28c452987c114b21c544f7800f06ee1cf422591c517ca1b3c24291ba94b3005400c8d42946300546c0913d1afd252600891df129226b2510c015002232dc6bb4a0d802a00740088cb71af122566498935141a288451887270302225452ac66903021f0438a86c513de0ddc39e908b2346342c62884d6912b00646298c55112a39ba518ca211e6628c47a88f4d227a3d3a518c015003228c47388ddd0e2a1b142a2911d148b02c451ecabf07fd28c632c85a5002200040d68509143f146c50f84349443169400e904f205a07bc45e90530cd21f04389c00110d21c4c4ff4a0d8b4a00540008661141a04fc35286e5144223346ed91351bb92336392894922a506b646a887d119a422492681ad246928866df8725143f127437a4a0d803a3cfa4f7c7c10dca26dc4eccebd0f1d22562d280010dea1fd4435886909b21294876851f098a225428548bd860622f24e0c49d22d117d62fa8642937b198c8da49b981121dd24dac24707fd10b632a842c8dfb1bf4295473785f60b1484182550e6d23262d288c88af71efc42d857a93533b243208edc933b02143f949958d6e146c21a849d0f3d15ee0f7857a92db12ec0254957839207b494749498a3644ca2bdc1d10af627024a2c66f176524d604487f29263129c3cf491198f6317c663473796e2222209cc303249a431c91a873703d204e2481c37d15e923ce00d87f291d7401c73b436d84820db487848c78ea21d2245ac6e52561210623188b5108122f634281ad07c121961818864911f0c0c681405380a6229a443cb5d240d21d617d8a8890ab3aac00d8df4909b3f8c00d8e40905707d44de47d399263c4a3dbcf5713ce3d623d4c51b0a0625223cbc30313a91dee8b588af11a61cba359c7bf10f60b3c3598be88ed319548038f3a8e5f303c8689220839f19a40e7469da5a21f9c48183308af70b142bd468785623712320c2cf1389170642d82c503a215ee17d8ae68a2307b45ea443181f21e8c55f44298f7e45aa201c8f30fb10d4602381e300c6023c7878403086e19347b88f7306a226a48d88e9514ce117c8878d86880719ac782435d86ba20921c2c2c5222d0d760008bfa86a319a47bb40938cd219ac7d5408f8126018c0f1804706ba0d440478385080219343ea86432122234c334866d1f0e15444cb90af0a1610c47be801d0a210e163368f80811f0d7402381e300c6024c1a88385011e10a420144d18f7e2962214c7d5041619a4786440380c6078c023809306ba0d441c2808f03de19a49738fb2811f10dc7c786691f2a023c7c5864d105a1f546c59091004a265c4da438586ba011c0f1806301260d440f78385098e19a49738faa870b19ac7c643519ee23dac334866d0cd63ddc7b48f6f13521544105830310ea431c1a680fb252e22b41a8435d83c63c2219ec49d221508463368f8281f7192c8769118812703ec0234063808e19a4023821104f2018c3258645098e024c7d5833d06b9024e263821104f2018c023864b0c8a024c3ec864b0c8a0cf47bf840308c207dc34383848807192c97f8e270c9a10a2108c27900c6078c023864b0c8a084426388b908063eac5ac8fa0880707bc98192f7011d0846023864b0c8a22e413c806303de472c7814063808e) (ReplayFast.packedGroup 6 0x6458b8e14818315ec0d680fb0186028c04781390b6a00043b980c115e6095426184370032385c70d81ef146223ea09cc1ad0186028c04785b50032064452c80371c2503062618551132e442406088ad1162167c85a89250ff204e20bfc019003a384207dc0c30af6028c04780fb035a0a9c00c80010b6a1954203811302fe23aa153c5b50caa101c00c84c3054e401c70d42a7995622bc20741ad8186006400e80a3011e16d470840fb835a03ec06180150032028c04782a7067a0a2c2da8d50867b044c6eb42a781860064051808f112216d41538e6a84bb283c6ee41ad81f6195420380c3002a0064051808f035a097419e86650b6a459c6ab433d8caa101c8038ddc84bb22442da8655080e401c73841ad8af6030c00a80190022028c04781ad04ba0cf433289ad0a36141c28485490b2e23dc6a1433d9a9e0e04579873703a5097644885b51c2503ee0618019003a028c04780fb0b6a398207dc01d0b6a221a061c0a3011e030c07d8bb71d1903ee12e80c3075615ec051808f01f61954203833d02260d3a19ec303104a1fe43d240fb880e195424886550aa20c0c86e87d50fea1c3c1a680fb2579097612e80c30146023c19e8361176e028c04781d30702030c1d5876b1de90d865db8ee4867b15ec12e80c30756101c051808f06062bcc0e982550472327c19e8ee51de61964682433d83de438491c425d8756195406184070af6028c047825d067a0a2c44886651ace45940f68eef028a1d6219ec1131dc509762bd83ab0186028c047825d067a199432a840722ce3a4219ec8b51dd109763b9825d0106107c1819083117e216c42c834d11a642d43ff9235058a1c343a08dfc84bb0c0c3df879710b621ec165924d2106431c0f483b106c20974437888a81871a741d5857b0146023c06184370db219e42a49245090a3d62061c69d075610342bd80a3011e021c2618987238219e42b8885b0a9a1f9c40b8af3176e0954061417f883e130c181865521062c1442b885b08aa05dc461838102b2165c19e8494818727b484180c501860c040bf84e910811b668e0840f90b6103a34ec6d9010e0eac2bd80a3011e470442d840f0702074c5db869d1e9a1c8c3b5c66f0d4a1802391cb5d1bd11b661d5857b0caa021c20380a3011e470442d840f0db2224433286b30d3a459c8b28dec8db3021c32a84070d66401c60d9076881f0c0c3d243ab881e028c04783ab0db22edc76d46d98af6028c047876b12aa146c3918773176e380404186d88ed72bcc0e9811304aa08e45498eec8757103c1d5840f1d0d0eae051808f0756044c7454759a2ce3bc21d5c0a3011e255428d83ab0e47009c0b289eb107a0d0457981d315f2016a1d5c0a3011e2554292851b0702074c11c8403058a1dd40418e0324661b7c32983ab0e451d0620492311c0516de0b285b68bab146c4aa45b78b6e49142ea88ab1711103e051808f0b6a103a39bc027171226ec386859707a214248be851b10791c364f592111711115e0bb8d3c881f15ec051808f0e1a074c5db81130472115c7328e73010e1d046a98b5d081e39b222bce1103a608e408984571c2a103e261808712aa001c4c38679118a103c8cf4457810e4704359874110b621ec3ac845708122d749188d5488af39bc22b8e708d831b043ca470d80fe15ec05187730db31f8c4068007121a129c12086b511120274167815e8d3b074c11c87408af7028c047869d0af616d400c8e0e8b6b0e045798b89137616d4489469d8af618662718e848c031b943e08ae313dd17064ee89968227044c922457b8146180c047451f90f6216c50787591ebd12468038e90884315444f48938867f12ec66641498112001c4628b2c826f23346bd40a3829204dc30080a309220224210833f002a07b437587bf000e1f9c42d88b10a3e14e428a8549215e073c767924d1de9147e00a87e703da3b6c22f869d039e3b7a248c0a30c0204dc0a486eb01123fdc19f84210c3226a2210c0890dd6117400a800712fa22942a4924921fd0cfe044801503da1efc2e089c48147180421b813702921bac0e484910022007428f8c930af63a1c29c91270a2a028c2ac862d11c610bc4188be481471bac89385b10a72145445c91dd081646f42b584210c6e0e1c5758915023a0e94051833f001e01ec01f457b8dd63944743451f8922007409b81490dd63fdc74344918c0204dc0a486eb0db2022428f87e70af63a1c29c88b90a2a19642a484910e1a25f40e784bb08aa1a445f292cc8af71bac20687368a3f052409b80890db21dac8ee86eb000e15ec4628d691db614e489385970b62147c24c476b81121bac8c746d98dd63fdc3b546018db218023b5c6eb0e6f02248c78e868db302241334601826e356c09b8a5289233a147468e9125de3a3a09bc1490dd618042488149026e267400e8601086e102c0e48771240d18662058aa28c03267400a81370292148c6bd85390c3218cc2558a588a47005400e8d7887db1f8486143218a721864255863285272864861428b8dd6067209bc08502921bac09b802123ba0a2c00e829307da130c29186010a72449c28a85970b6215243b592510641180626191dd1e863d1c0f786010a9215742ac88fb080a0954278c7c10cd213c452346018dd61454454858c8a47130c21b80850dd61c9c18185230a72449c28a91bd0b2e))) (q (ReplayFast.packedGroup 6 0xfd44a5828d113d18ce3e890fd07ea147c319418b807a19cc3e8894b07ea062c32f468b851647e434541e5807a19cc13881e48d170a2c022868a835f1b9c0d7453f8f32129c357431b859e44fa145c4e31d05063e01686570dc20bdc909853b0a7e4a0a022c0450d62011432b86650fa20114145831b000e243479189bf1e5e3c8c234835f031e13cc24e85291e561b44557428b85160c6e0438e828517011432b8665000e2434250918f10c61b847978f2b0c6a1e645d5418f80622612086c40914f1011633a810d008a19940c7803d0c2e0c6a0c7c03d081246ac8b340458cea043414586eb0cca044c02280890d1a3f040c78ea88d1b19d4086828b0cca044c02280890d1a1f4234dca190d8d1a368cd8f228d1719cc51c463f89ee42ca227c6dd089d124631784908bd306a44ab45e7803624422e8c01b105501be193806e8b1b1b942c6459f80362faa2bdc645120115de1b191748acf0fa457c454d868a25921fdc83f07f514a6332869a8a4701c4969451f8a5a3b121d3c5e9074d14261f9863e89f7321c2e844ef8dce323a038c071166d13a604191888547298490341078546041a267c017198d12c62778b6282f30ea40bc41fd8dd207f2051c1a9014511b600d893683f3005c0fc444f8cae1c72221c65b0acd0cfe04386b284f311a432a8d3f23bd0436955810c82d3441415a92770012133c53e89ac821b05a408684431d0505a60868443010e05a48068fcd0e5a1acc8154169810e05a419f82790b521b9c2af840b199a12ec861846d08e242ac4a38514867f157c85585970b66113c19f90c282d30434221816909623c42273c16725c912c639680870d663caa0b4c10d0886400c0b48279110223142508ba682d3400c043866502d212c428985970b663334227917089631f8c84d82c98a3647fa0b4c55b02d216b4164444f88da11c419442c98cca155c16441698cca155c2ad8b7902d20b2650c84050daa0b22221c03d0cca47e418d418f91024632086c10d031e083c22185372025110e76080870dde463a107c6ef13a1063e377840b0ce600f48fc90870ce612c4328410d8dde3fdc08686650dde102c107818f0886113c2af90ab1652112422685db0fc244da0c7c6ef1d52063c043918d104209e2227c20f021a110c13c872d011232447978c8d1e5a3cac2d484a10f32334424c88d90aee22ec4608529120a24fc8ec86af0efa08ec27386d30f6a248a221c6ef031f0c540c7420f821a3c8a0ffc5b306f61e6c58c81151a1e054a086c665007a47e4843838b0cca00f484388f123f20ff4377872d041e043422181ff0d7a47d20ffc673159a1b2434681fe821b00f4339844f021a1a2c0ff44d3a17216b4763420f8eda47c41078afa892305a44704329880a16b428985e716f10b263658ad30d8d0a9e314895283e7128c446409f86061a145ce898b11960f8416682c9076a17ec0f9908c80cf19ac20490a309a6426413b803b0d96037411984fb00ce027c96a40fba60a3fd2061cf190147124407d8011054e030c0518329081642542744329802a006400e832889bb0bc4547449183de03ec00a801d0022028c248840b0dd642546bc8d35224e19142cb925b0f121c4a248c0fb002a007415380a31afa0d3c7a040fb81f6044c28440fb892203ec061808f0112142435984dc8a13030c15384911ea913763df86eb08163d7428f8659231e3d0a194ce7320ae0ca46f041d989460762268c5a506c3287c43542a7814603ec153840d069e0d842688491000200546118c2709b913a600a8d7e89a320b405182a7069e030c6bf436181460a9c1a7840706c2004400a800f007635ea1b0c49101460a9c061819100763d32153c0fb01460a9c000801d002a0d842688c31185e137613b925b15e60d3404785a50c562522268c2a70146006400e8e1104ee496c579837721250d8605182a7002a00741b08b5d1e7d0a9e06182a709223d0a153c0a304ee2bcc153449189a22edc044808e81f7028c6498491069e137407d8d768923324c26e8491176e007479844919926023c2488f3089bb324c0618f36892b15448754491803a26e207dc015176e03ec047440f8702023a1d8c5a5011d030e0518a2f01850eae010816515b906b628d8a2a8187028c06183ab035a1bac7fb80a30756004406181ad0816425429141ad9926005400c801d035a101c32a834f200e370445e8de4835b398c0d68dcc875724d4047433d8dae094a07dc08901f504de00388c509463adc929861c8187023c05180c3067a004400a83ab080e195409b84dd0762401c6c143b1880e425209bc011176a005409b43ab811e169419e8015003a000406180a307560ec42078dd10e7e496a207cc2f1862296a1d8c33d014609dc92d8377212605fa1d5c33d002a006400e801101460d8484a8409035a39821b0c0111a52372a1a7c407221d0cf64dc808e854f243c047421d8aa23d1a09cd2371aad03ae10e80ea8187028c0618011003a006400a8c930272101c84a8d768273394c0d68dbc8187023c05180890b4a324c487813901863cca09cc03b027106b60198715004e03cc218812b120d030e1c792d1118a030c2038768827306440448b5d1b7a03ee3df8df6818740d459682770cc22b12060c01d0032398a051c0a3011e16d406080c3003237c2060c1ad0146023c06180c10b6a) (q (ReplayFast.packedGroup 6 0xb64954818b0cae0a240948b2705c9062e37792a903160b8216cc0e900d20a3617387bc81d301140658b5d0545032e022801100d2032c37783210a72111c8938537165220f42559184819701a407480cb05c20b62065d31100d219ac2af80cb115232242af8b29051a163216cd31100d219ac30d86ef00de185c4e8857d0e621c448bb82dd057e25cc2978a1905b2156c54f84050d8e1b5432f42d9943219ac113844d0b7e1f84314848881d34c44034866b0c361bbc01e83fd20360f7c2ab855b06220c2c258846f07220ffa037c0e900dd0a4e7a3801d1e39069626984c880d301a414991f90cde0b640d2429380d20a4c0228011060a0c4e18986eb23ba2c5c29c912723da264c585855725b60fc48a0430580d20c84149cb5d05250a967e080191c8d0a4e1828f310526011420484bd12ea0a9426244bd8a4e0112182c29300d2011400b8d77060a0a940eb8b48860b006c00b877308460f3c60e866b0fa2311432b8d55013e354a149c069008a10241518305052625d41744329a29633c2149c29301464c147f14293803a005c0eb8d9b260a36a2034c069052600dc277429380d219bc14991f909f90a4e0348293008a032c29342938cde26fc25e855f0dce04a428a85ad0b6614b41948465052513f616c84bc83ff3f9400a8dd481971b9c2af85150a5e04a40228011081205942d9832903fe032c05784fd218507fe2af866f03fd12b623980131c491246181841b87c22c0c342438b879e36bc0098e46860b0c1400e80171b390c167e780151b790ba686b838a85ab215400e914884f709ec6af801d1ac509ee00a80171d5503b6076801500323502076cd5f002637d2034c04500220c140768cb71e7a00446bb8013002e383c79892c900d212745fb8f0081db2d74182804504f603b46db82a585d23d1c00b8d8281db09ec0458305008a004416a841b01da0a942488f2c854b124432e8011054a12b43d5831d1e5e3ca479587990ea62e4c96480690d3a439216ac0450812131401e81d705a913165a48f2284f70c1402280110a4e1974299851f259209ec262849d169e0c0c8728bf71ecd131632e84c48b8f0c0c5a74533808a1244293cca91c22004c6bc451f9aea004c70644d3802e006c6a544c99b7a004c72944c58a724b2413d8bc1217644ac08c44bf8dc214ec22144739b1a006c6a244238846374c00d8d568847004c00b8e66883726142798168879f005c1e743fba02a006c72743cf8036075c6a44305808a0c145108f12860b0c141fd841b006e0f3a20dc3ed1e3e00446b980131c16111c034849d17ee018a1f6c4091e2a33c400d803707d90fee00a88bd16ba360a1fac4091af200dc16a4305860a204478843ed95ca382a182c011060a03b40b485df0cd6005451c8d74860b006400e8409060a0b521e7c0110812003a034c539088e27ac41e869300d10e865f08fe2871748147e04305807a00dc86b41a18032399a022c0450dde1fcc04484e313a239fa022c1a1008a4574022855f0dce138c28a851b0d623a1a022c7f30106138c0d0804505ff3a446f88e8505d3092c1818ad884f722e4325827a85b7071416d81c685cb12f4173842b029e1c1a11fc9bf047d0b8695486ef05ce10ac01682bf07860c7c1f8915b22ee06fc01682e713a20b4e12581d481df0ecc20d40ed8dc219ac07680ee835f0bb416941a18342011405184e31d01069633587d10dd6157c0d281ae851b19ac3e8855f02520a3459484c90a5e0fea11fc66f05c2486a0d0c1a100de138c74084e3008a0684377823f108e177c6ad423f89c63a1c27181a10dde15f497f8b64847712845fb40ed8cca03b20d0c1a1255e08ec30c40ed81da13cc8af84d28477138c022823b260a3ad211dc1a109c6011411d81ef0faa42249268e9084771cb474641a18cd60684204823b0dce0b9211dc1a109c63a347488e851d1e3a0474987530f3218e20d0c04503920b640d080451d0a0ba464c8f131e7a325479d8f390f320c1417f87d70fb21f5447c90c1211208ec79888910f7635da11dc0870eee476442f896b0b8e149c11f823b097e131444c42e99e26021c9718d77006e22441748f30834301140e4840907161b9c0d0438b808a0e2c18184e31d210e2e2718e810fea42d48698e8e85cb44dc32f82e18dce157c0948515097a16b4296842305250b663738409034344dc2af84730dce0fd409485150bb60a348c18a190ec2304c0d083cf0d7231da146c1290dce157c28a85db07d905a629489ad02d21b5428f41ff8f5e07fa0b4c5290daa05a2134c79923b107fe25784f509da11320d1c5c307fe0b841b183588317278c3824045831607fc1fe8557008a09a416c81a3051a200a16cc67323f200f4377901b07fa155c472830b06220e2c16c83f305ca32e41ac83a10e3e14cc34d42d9a3f200f41c683ff05b21c6c1c88533143109a60ff818b007a1bbc339901b06160c4402284090d164514319865f1a2634da104c3ff04d20822269d0fd09a51ac625083c0897b12f461f469d893a2fda0ffc1ff22b21fca0ffc18b0dde095c2af812903fe2ca212bc6ef06f62c646938256892300f45d243df87be2c542ab8a1884f72ecc29c844709224adc8ab8a1500d1062e14591f9051601140c5803d04f6207c68c8b9083170a2c345804503151a3635f8642831719cc0c5803d0fa2) (ReplayFast.packedGroup 6 0x163238bd2dd0e271f043728671080e04fc24286510d5a422c36d8a07193a4b7a387c8f51fb51b662f184ae8da7007400c8e608d8f178c2a346bf894e1a9a35ec01d002a372a35cc07f010a389a359c8111e2d1a7691982348d3700546bd46938226023a0d0c01d03411a462d488148d1719b43e843b38766133a2dec97119d905be2d785bd02dd065e57881968ce7006400a8d5084133f2c1044667a3aa3cfa268c08909a1197e2d183608bf719b4023459d805e0d82191cfcf1b3a38d48908fd484df06142dc41dd8bba02ba01cc26f007217ec191864b0cce2cac1198c4106de065c14f83ff0616315c86581dc864709bc01c8b090b3a294419146418b4a0e3a31cc45f217d18ce079801f00e5186e3fa90b506b60acc38b8a4e8bff410c8178a711cad17ee1378b308bcf17842dc428f8dde0dec58c879b051e26ec2d98d0e8bbf06e45a045d398d23f92216c539085a42ea2e2c0c90ecd16b637385390a2a15248c845578aa23c722aac6e313a1147604483608a2333d428d8a1a89fb020c0098ccc89df18bc31385b88997231c37f40818102001a238c45b08e110ee45888c5114a10ea24bc01708ba11c63ea9091087e492c0774453852232cc11344518ece031c4dd442d907a0d043d0431b810604e2180c5a325210bf60fa8c4e8597235439742c785f6425a140c6ef070e14bc16e897283cb38e49598da08333117c0cc419d8c8622bc451911a833332bc21e415d86de03e209cc0130fe504961ff82470465014600388d5118a014400491df135a127428d81388243152415a405188d244148aa85490976049201ec051024211a401e80a3055201142ab819c82432d740ae81210076360c13380871d21057601e830309fa048401d92f31d1904e628384970a9204e209ec087063504e625d82b4807b048401d803d02720054145413996ba048401e8d74824b141c24b851b093a10b2090c19100a101a62d2813d0c8a0d82028c121086e01a4092803b02ba066409c80a300a23d9a0ccc121003a2d7418189550a36144418180a31b0a4374277868507c20d6c0438083058a1a440f189eb1a810576092806916ba16b47a3803b16ba177c0f6924d10b64704896412580d2028c0908409086e0574982813900a22f442af8e7c80a300744aa851d03da168c3ec92e30c861fd44ff880721820c0417e88d3127e47cc672928905960aac1408a4f0efe17ec2aa88df1066226c092819900a104e600e80a316ba37bc2d186431186470475b81391ad90576034815d16ba16b420487f3010607920aecb5d024201a42d680a30812174c33285e703da0514926885b10b2202446991c10f7e42d40419235058e17fc30d8cef251215bc2a4845108a6115423884cb00aa17140ae81248c372f4473445ff97a237ea2f3c06916ba019c2efc4fd1ac5174e0348b5d0392304497345ad800200542778dd280d32d7440882e900d200ec14540698b5a204403486650812190c5e88b011c1916b64088f228b1b021c2adccdb1999127e46a928883cb2f447334069902207942ad849f00761634760808700d1127e33580670b1a127c760458d88c2259a2afc08311e5156e5ae881105d2019c2718eba83ef02243df41e596ba20446ba4069802a1f8c0348f288243011478c80e9808a019c74581f703ca011404381210c8203a40c08f5681d307dc074813f08d2079405182a9008a155e2cd86f083ef0794074806716ba01140fb8537905a359a0fbcb5d008a102404381f710b614dc0f68641249a1eda29bc08716ba011457e8dcc83ef021c8e085ff003a37320f2c0e9008a14dc00a81e508d2019c4088ebf010e1acc2cd901e83cb0114033881120220e8c75f40e981d220b4090c04516ba35f2074cb5d008a07944088db3203a00540fb80671d7e021c07481810ede407a074c087008a2d746d9901108c2155c0748e4b03ee005489f8a05058a048451941e5808a10240f28087010648042ad8bd11c95156e022840917062f4425e41e584ce07922abc4a30bcd07965ae80451b660aa45ae81e48a6f01145ae88111b6514ce0418afc88af020c51a8457199911be1b4822e81d303a421b846f080103a621b840116ba01146e690111fba19cc074905725b2398c2998ed9183e2c2482e82fb16cd14ce00a80890fc620342e940e9802a00f404481f70bfe207c13882fb01d114b604380831bf113f604384ef917a1fca200c401008d134e2538a84899304746838116897b021c0418dfe8093012458189d48963006c4b144898c86006c2518b7288e721f461a446f808a20bc78c4447a1d23c9a222cf2301463c521fed2a903490f7e00e801b1c65068e00b847280cb0224032405980b2068a0b7c16f02ad0f06251801b07822474773439183ea27fa190c02921f50c4e0418e36862336ec5fb8d88808b019c0224137803604da182c01b08890b9620e859f19cd0b864a688c485b3128c5fb42899c421a9c6c4418d80260fda0c3c18d030e0f343a7423f8052092c85e41a38622068a0c5cfe50036390a0b4c2c50f3504a64cf90c681d3213c43d81b119e60aca065c2cf0f3227d2034c1f708c22582022c069019603a402280110252201411f81690dde19ac77d8539088e449c29b8b2913262a342eb920b09ee053c3638a9f058504a607480cb008a004418940e980d2011400880e90cd6)))) (q (q (ReplayFast.packedGroup 6 0x2a0c28d835b0e1605941a842b98b46167212dc02f16ba19ac2d189510fea21ac25d8a830a360d341ad870b046e08d42738350831b02a41be8fd11fde168c7f5808701da096c3fa8c43127e20941a6818d0ff22ec412a80b121060b7415c437d8152021c1548fef1fd6096c49e8f6f0eb60e5c3da425b8b46266471c418d966208dc0e089c6817b382c0c68d72815303b478c80351e22096c21280bd015217047eb837d024d0eb62cb85a5011e0e043608af28153021c26183ad10d216940478af304aa02a442f8fe2817b096c21280870986104464981810179104620784c3090908ae043822a8763190c457843f0822219a1cbc3691761096e0768453072e00d4788825b08a6126c04384c3017a1bb44e883b10ded126e04384c308a6126c42f8fe110ca3f8a24dc4c304b6103c242d1070a92154c17d808709862a24461849a881f165c2d2840f136d11e63fa886711fa2fd42a486fc88a7096c076803508a6030c7e2445384b610dc1b385c10a92121478e425b84b61096261808712a23c7a115c22b00221eaa12dc0ed04b61c9c66f8cdd0986021c43083670c8621a42e485f1115e260427085710849096e78c8643115e130c043899704b50e5e5348fdc86ff130c43443738bde11e420242b985f60aea12dc9512001089e22f898e81db03b40a0420f86ee27ba104c5530a560bec3448a11210503b607686e7065907860fe873081db03b40f08f1d104a176478940ed806a3c4205ec85f1f9d00d601a837f017a03b41048f188283011478b40bd81da0e5c01a8e81006a3c740a0803504e2172c3f38f16806b03b41cb80ed006a083c01a80bd01d908261b980bd913a19b4377804504e2082457b80bd16510826022822721de114a05ec44901790786377832c817b176c12d85be806b02f40f0803501da0074412882106e63a7a0f0c1e1017a050404384c301da0dcc7ad8acf0bf502f607682090572050405e927b1d250ae615c8209806a007410480ed06e623242fd437f872e03b2104c03501da007404387eb220607241b98ad50801078601a801d01da07241b9899d080102f61cb8e90806b07847a081e11d0e03b41cb80bd03c2082401a8505052500d61048015017a0784076821d098600d44cb9109115a165c2d2892506fe17ea01ac66d006a374a104c0bd03c203b40a08373041114168d88f4886e709c45984209809e17ec4408085071e2314359906883c302f41048c6303c200546be41e1802a356c076839701da005444e81e11b050c2e2d18504841303b41388b31126a17ea0f0d1b11b0902f605e881103c21cdc35e4035806a08220f0c407002a00640f08dd71a5e39aa0f0c015002200040768271113a2cc41928d7b03c20d82104c6ed06e6406c1858208817b02f415cc8111d1102f64088f3f0b7a03b43368271027e237411b836f057202f43de45bd81da09c459881c90e4600d46198239080202147a685bd1af51a5e1a682ba885b095411c88428283324c076c0ed1e2603b474080ed02823c54216869b01da1a5c39180351ae611744c3469781da050478a45e58f821bac2f285168a2322944588b56885b1cdc0eb42b3801a1c8a115c4c30a21050639b87130566050413886c511ba08dc21682710cda0e0c1f483c30792077c364822b0d2e2da2159c2b30cda2f0c1388c2d186608dc129834d053a26840ef42b38d3617ec3898141056600443bb42b38d3603b4138866d110a220443d88c50fc20d6c15982fb11ba30cc53681de8fc31aa4721471382821a6c180c6eb065905063f0871309c6000434d80ed04e208dc1a687e709863c740a08f1f06023c6a3f3d1b11e3d1c4e38987e181da3c62389c69b01da4b7421b8bfd0e2617ec26185a522123c723d2c7eb22061aa23bbc5f50e5f191c196472d9e7229bc79b47179e76328c79b46a98986012a339c4a910e1186604287a48597001c165425f894e320a076c7370e5e186433980ed04f610b412f46738c3200546bb8619002a007400880010e5e1a6c33986a9054616dc0b281ff09e616846e88393059e09343a987990986146c3818873123e0d34461911f17111aa639786730c3210b40088805002a00643bb8d548ce719cc30c801d065119ce30c869b0ce61cbc12fc6a902ca1c8c5e188dd0e8205543a985db04be16e2339c4c3002a006400084370ce617046ab871712a2356230cc72d0c310b2e45882ca8f7b27dc1ff47b7810637ea196c4c3010e0d9c19688688d532ff439745e58d52179436d472d8fea42d43ec90c10e5910b6205842d21b51ed628d87528f57021c26187a18b463332397c72f0f4200546bb47a580fe388a3d0c72f1e0226743978e848edf2fe457f472f8e5e00546ad872f003a0ca43b7872f002a3abc6c0877784e21cfc11b476f8d3617ec3978015112a35f2397c72f1cfe02243b7472f8e5e17ea3b8c2cf16fd1cbe442872e8edf1efc397476b84720d3453a476988162f423accdeb08ba418a359c4c3173d1a6e34d86b28ea7009c41e8dab13d51a6e408869b1e651d0601385450b3627ac26e883c8d37204434d8e8889e71b8429d8992885b059401384f308591a6e34d8737806a1c8a34dc8110d364704397c87b109e1cb63368271186608dc11c834d11da06c2391c2711866207c5c88a95046d1c7657e904c8b430fe42d0409b848212a404d471b8b46) (q (ReplayFast.packedGroup 6 0x14740f1837b0f7608d411c8d4f1bb62b6c6ef42218b461e6425382411c89086e332889108d21954294876d0441067e017837282e70b9c10d404980260122080c65d005e0402090c1c9024209640cf8172820308fc080421b9d620b020cfc07107da08620b9c19f04360bf47ad8407005e072417f80671e96197468f841308363d5c7aa8355095a35f40b982550721104e8218413212a3702209c7d511de422484891230826411217fc65d005e101c3ef82e716de0404190823f8a9a0b6a10dc19f05fa3d6c0d7821b0cba347c3d184e105fe3d5c0b9c02f0cba190c3fa841b216a23f46be817309ce0ac411f8e1485ff370432184e716d90bf6745819f89c2067c17f82fd00ce101c017875b0a36303443f84f5084a425424344258eb6146c606887f09ea1974317926085fb00bc1a78d2905f90bfe749865d005e3a1432f80831d1e168c32e87f5083623f449f84cb05fd067e270819f084a086c28242ab88ca36fa10dc21b08fa00cc5f34173869a0aac0b9822e8a0b197468f81af0f46148c282853f170a141a29fc5a30cba0f7c49e8b851c1114162828f388a47197468f81af005e126a283ce19089a3602282c5a307be310c1a682d11c1d109621281c9088e00fc0c84425835e197468f802f0cca26b429e85410849132e17d864311a61e64621850b0efa0aac2a487b30995067e270865d005e3a4c0cf84d11e1d067e0cf834f0c86361470e84e781062692270c65d1a3e00bc17381c7048a1f7c08083210a9a0ffc1b7874305750bf63ea8f53212242244778f651b0a3d8417e84131ecd12de68a8e7e833f0d3c0d7802f02ca1c1c16282f32256067c10481830a3626ec0aa834d0b2e48a479e44138cd206621bec4a717ed096612c837d1e3200bc2038c070cb2051c20944458e820642209c4131e2e3c740a48f1288273fbc7ec877b20010df601b8f191e3e496c1a685a318863c6a12cc037005e34a2090c0b7006e048412c8445096e00bc209837d010e19742fa865f092241ba1bec65d0bea0df225bc65d1a3e072401787df05ce040419081d50a9a0b6c02e8190888b096409080b7006e2d740e484450cba0864378857c888b197401787df05ce0404190854d05b62fbc5d9836f0c960b0210cc7e5166e086414e8bd684b3048405b8037088a104c32e802f1a3e17d412c84ad999e197415e83ff0cd22e1405887cb0d9218fc90a4445816e00dc0e48523088a12b47ab8db70cba347c01784070c861f5c46188f91c2a2b6c025853f047212ec3688cd3226e02c494644458cba251404387f30cba1112256c5a3010e19742ce449f87c2310c17d8696824302dc090803680ff01fc00990e282e708e487a411598320c841258215022a07aa090c12107da05ca24dc0b1179a121611b824508cf0dd41ff4465970a113472a4173816e111c32e802f02e617d412cc0870cba00bc2298dd70faa42243f980131cd6092c5f68ab504aa0962229c0870cba197a226c01301190df681c85a307be2e1472a4173810e00bc1be865d1a3e00bc8ef849d02e621c411c8bcc888f1c9408880a51f9111166c28013181510960588a19179a289c3674121810e0484209c65d005e17d47a94121805e477c24e89ad0a361fd443090ed1eb612ec090850687db15142cd8b3714520bdc1d3c699074e1c7a1efc0831331026e00c809a82df0fc40b743958106134a140c3f105010d86206922c860b020c18243558552111a195c0451e7d068e0d184ac8653338c19441a3881a068a152c3df05490c8e3748576859b01141ca4039807234c2153c0330c6500f60d4803c81d306a4074427d8816433a10cc2f725810826013883c83e312dc01a41e183263f120d7c219035d064e13e8034831b01148de4173808a3d5a0a4c5510bb2127a01bc0371d0102a637180a881db1894153403781da00dc78c40a98cb215f201bc0351e2202a478b8037029219ac35283ed09c505265ae84e319e200dc076865909c60044043814903820d820a4c59b08d228a427a81810cd604a43a692708013168c003855b11aa231400489c1093104a6204874117a102f6013816514662d7419d8706806f02a478b8037017a324c5ae80870ee6052415191c1000e1fbc42d887b124e235441b8173011e1adc49c81930a9206340948aad1e3504a67f08fcf1b3e3f8c91a81290606153c92686f906560b341aa81f1211a1cca0c6c85b16ba1024507855304120bec544832282e70a8c043838103a608e4300817312aa47bc29284a30d4e369a0a4c037017a00d42da8149011d05ce7e784291fc505265ae8cf10b4a19ac043814913ae12ec2a4844d08aa3c6c3b78444817b05cc5ae80bd0c8505ce01b85b5011e0634043866b0b561694335802f10d21bd443584bb093a146c217870b08ca119c0b991e91a15063601791df135a127428d85b517be023a0c5c1e12109061e5878186806f02a40c6818b0b4600dc3878fea806f02a40c6818b0c86234c0438a8512a212ec3ad87f32512104c2a491c3006e0ca20c5cfef1ffe3f94292842503162552212cfe52622174c4aa418d831a3c7a1bec5a32272477a0c6c18d1e35096e8ef89ad0a52175c27b85ee831b063412d837d010e3c4c208c02b0b461d6c1b0851b0e620b748bb87f086fb021c2d189991c15096e043825b0fe600443358b5d0b4625443fa886b0976) (ReplayFast.packedGroup 6 0x425441287d70ff2440c10d92f305360bec12c84bd017638a43598dfe84b31fe4950825510a220e43628bfb046608dc620800104720d341b78a1707fe0b1409582bf022e192c0ad80470b52052a10dceed0bea1acc18a8fae83f702f409081290bd207ec41289ff04aa209c11b8de30e7e37020fdc121017a04a40f185e913fe095459887f5127e209441382371bc636441a6869083c73d6c094c0e9017a048409481e303f6086c41287f92542095497983b70fea43b42d1802f080e2fec11b8001069a2a144a8875b2512293c26c85cf0986130484a85510a9631841de421b8fea24fc876882510fa1f6447485a32512154479b8f5d05fe3d7a0fdc7f5127e20943fc87d92182168c20688271afe4a845fd8255000208dc3ad834d056a1dfc61c894883c73d840f789ff04aa08dc1a68f3d0c563d92094c0e9017a048409481e303f6086c203802f212a10dc41287f904b20a6c2748951218a130c25b42598b46096427489510986125477a4259862a17d4746421b880e00bc84a8669213a011c274893512a200642618df083f7078c41287f903f635fc14d87f5127e20942d1821b24b62fec1a6881504b1086e274895109860e546a041fb802a0bf449a837283c7168c01784070fb2209486087f9104e09fc3dc8d7f212a1bdc7464129817a0484074812903c60484074821b017a3d84203802f212a20943fc829b09d23a4c0fd85c11f7d086e203802f212a19a484e804709d207ee2d2893510d200642618e0683c7101c01790950316078c01792f307260bec32381fb0e61078e77b85c120fd04a6017812904f2086c0178669213a011c2d281e3061509e66f58e7b002a0bf40418fb90b4a078c1c7907e8253101c0c58129043720943fc8827053637bc2108d98825320b46f540e9817a0484203821b0cb2301c0a380e9025240e4982906e825304a47a98659005e197c4128001010e2fec1a78ee48253301c2cd8a2909ea1274243862f0b22164c0948279105a4a546a74279945212742a282090af60d4a094cddf208241d483c8015111d03a610d8c07017a04845ae80e90cb2101c0a3803d0cd6019c6038a29093a09e4094852d150904a6514849d02520d4e5fb804684f32d744168dc8843709e410d8a0c81d303a48218dc1002a2c8a13cc2790437048405e821b16ba0d4c7a943ed84aa0ad21a9cb5d0fea24fc412864311a61f6486085a3081a1d6c944856f1e9a07bc4ff8bfb04aa000415a8a8512a2349469184d9094a17e48c342b5846608dc11c834d0f02285a14dc79d166109fe0008410843702f4090827f043620b414d8dd91bb636fc89e8ddc853700f46bb421b824202f413f821b1b0a168c33481c9044a00bc32188c311a60a6c0be83ed0a3a2d1c49c8b2d0c8e146c2a484bb0c3637146e18dbf03de1c2c3cc835316490a6e41287f90eb6146c6bf8bfb25420954620875314b109fe05e8121056a086c0178d8504fe000400c84111a8509fe2d186430eb6146c13f89d103ee0fb213fc6431186192c323919d0a3a10d4023849d09ea2cc41bd8493053609fc42243ed898e363a1b9c0470c96211a15ac02f080e062c0fe8669210a427402385a503c60ad428d830b01121ba45fb8643093a234c21792890d1e15243a582fb0f7e4bcc00c8d5286170f7c6ac42b58b4a21aa0f1c5a5011200544e286b70fd6275c1628835232a0d343d440bd83c602f42a2915304f335f410dc82d0241078e05e859b08aa15148a98c370242078c4168a671b05078e05e8a29093a15148a9802f135a04fc3718c370242078c2d186610caa086c13b925b04660d3411c830b19ca35ea10dc6f5105a021c6b241e3a0f241049748dde817b02f410d81e30caa00bc2fa834f1d15078e10d80bd024200bc0f1865504f21fd43ec882524b642d486087f9069a1eec6f18be91b81078e10d80bd024200bc7ad865504f21f64412827724b643043fc8b31069a1eec0f182611bc509e62fa853680a703940298980843702f410d88911e95086e05e813f04361bc413c8f4a843702f40908f5b056a41b410d8dd6856b101c32a9085005e26b48ef852904b614f42a0849d09ee28642fe82b50c0a18444f08bf703c5086e00a81ed20e22094866885104aa06cc59882c5064a127a05ec13f024202f4378821b06e61954017834f0a420e4e2fa8e9286e702f401783930b460dcc92d834d105a1fd46bb8a831b010e4e4168d8486e7168c32a882d0bea1fd46b08d6b216a23f449f82ff8996434a10dc13f024202f4378827904360bfa1b6c0871d110bfe05e86610caa3d4c2d182ff04ee496c119834d04720c2c6728dbf1282376a185c84f1096230c89287830f661b3c25d84d50926127485442ff85fe35ea13cc02f135a14f42a08a19056a158439d827915c10bfe32a802f03da00544ca81e305fe0c2c0468e6f067e37f2185cecb1caa129c1b642ff8d8a0e5c1c987530472146c0d884df109d0bf6598837b04aa08d411c8852817b02f42038655210a00bc32a84070fea20b42fa90ed05fa42542908e9285fb360c1858d84847f021c77440bd817a224410d40bd8392101c32a9085105a1fd487680bd105a00bc12d823f1bbd096e017825a817b02f46bd821b8a423d4a05ec02f135a146c29e8b470436078c16e80bd212d096600c80151aa908fe41287f90fb2430432a85210b46))) (q (ReplayFast.packedGroup 6 0x12c03f8f168097072402f865d170a040402f8139031205cc07d8f350cd6017c32e817316ba00bc2688d770fae440c3ea88ef080e017c32e8a0f1a3e2e140e480bb02e600bc0258af3093609541768d3313fd012e7118f911f263e541c881f5009609545cb867e8313197468f805f01f607240b9807f005e101c81c8a0f0312017c0b9903b0cba2e1472a802f1b7e004c4ca8391083e3e3209cc65d1a3e017c5c280fb039202ec0b9807f005e101c0d79009088e096c81c8dbf1caa004c498849b1f1903ee07d8067047e03ec5ae81950cba2e147488e1b0272360a12dc65d170a096a185c2ed195908fe32e802f092103ee0e4805f0cba0c2c11f8b8501f508fe03f81c900be065432e802f1a3e08fc0c4cccf0936062211fc65d170a197441280f981f211cc11f430b80be19740d78d1f03c606e417ec3ff06ee19843e382750d92052c36a84d70c4a181c68e4139810e04e2024c303009103e623980071bba004c738407f80fe03e402f80a30fa501fe32e8b850392017c32e807f020306e407dca2f020103e602f80a301f20bf407d82fd00fe017c07c80a304ee496c579834d06a20bfe78e85a511fd0bf602f807f05af09dc15a823281f336dc07c425989562cea07cc05f080e03e432c85450b3628a427a87a703023b5207cc07f01f228bc02f40f9855201fc02f825904ee496c1198c4106ee094c01783f901f216841f792671782450c21742b58dca4ac414dca4709e22a0212cc07f00be072432e81b9020300bc32e8d1f179a09145228ccf05da04020dccd1f035e078c3d18a3c832b101c02f865d141d01fe02f80a3006e19745c2805f014600dc0b9865d005e01fc94f81951d9a297476940bb8dbe06e412c407f80be028c01b865d253e01fc15a8e8a80ff00bc02f80a3006e197405d8d1f253e2bcc12a829b00fe02ae667849a80ff130c03f82d70156097c6a842d784be39ca03fc4c3143a01fc055825f1aad01fe50e8e7900fe37a215ac05f014600dc50e8e90853702ec02f80a30a4600da13fcd1f093509662a28071088506e632e81b88177017c05180370cba2e1405d41b98a8a166c59b82f7249d067e17681b88313197466781731a3e0af405883ff06ee1f1c18e81888177017c051803702e602ec0ca8e848177017c051803702e6197401781c91a3e02ec0388ccf057a0ffc1bb819f063a02c43e3818987ae062448b864b1779065602f80a3032a00da0cfc3770cba1b943e187950f1e2f8c3d840bb84b202ea0cac65d08f502ee02f80a3006e02ec0178195033e3bc47768ac91acd065650e819f032a381413cc5a507bd096602f80a3006e197494f41b98372070c14b8228837309145138aa118b1067e32e85f4832b3a9450e8e9e82e71bb40b940bb80be028c01b81af0cba00bc68f819f032a11d405d8c0d0a8217bc05180370cba078c1ff87c906ee1ec468e90d90aea192c0a540bb80be067c23a865d0175065602f80a3006e197468f81af033e078c1ff8377080e402443f835f0a7a15043b685d7096a2f2c2dd8194833f101c36f859b125a2cda0cac79309ee47920a5c0b10d9d02ee68f81af03c60ffc1bb92cb1796490c3c8405f80be36dc05d4121974e24ec5bf40bb8176017c04ac65d0a7221fc96484f52436011404a82d7032a13d409040958bae025425a4121832a4b2c93c405f817614e409082911652181469d8315005e2d042df81b90bc2177408c842f00be0642090c0bb080e00bc0908037212a06440cf83f107f20fa4757853904ee496c11983830ea6094a090c12101763abc29c802f080e052c84a8191033e0fa41f887d5104a42244138d7f16464a8452c82550ea6282a0cfceaf0a7200bc1d288792281052e05d8121033e3abc29c802f008a052c74287771e65052e02287d5124209647a9814b1e9a165c2898f511e9e152440d42598eee4c14748419f817614e401784070dce449c0cf9095132606e40b28167029e1a720cfc0bb1d5e048437391270b2e01140178407039209640cf913a84b33d4c0a5c7d521123d3412c903d0296310a12ccf4d0fb223a486087d521121f5c8928f4f059e1e6495083ed0e05067e05d85390dce14542ae85590a92449c90d8645005e16b43ea84bb2122246421f8455085e250c8c090c90b7e13dc61686cb016204ac22588d0824302ec090802f1fee192c32a921b16d211d429c8b750b02011413b82230f5e49e40cf81090c121b3a111d0ef0ad5048605d853916ea195490d8b6908ea454c01785810392011401f87690bae12d42b587ae817702ec0d4812083f719a4877874883c7091410a925682974a9c9504129878a08ca074c0831cd502f625e87f2817702f40908407039203a405d86590b36301c0a3845502523d540f792f30faa23bc3418aef06aa4112094ca29093a04a40a5835d1509052e0948659080e051c6038f3702923d7a094c659080e051c2cd845514ce3d9a05dc0bd024204a405d88251eaa052c3fc92a104aa07bc4288bfb0466006411c8e75103a395a0a5c12101d2078c05e8129017620943fc81fb1eaa4a8412a81ef0fae440c4288839005e07243628bfb046608dc62087ad000208e41a68a17058a086c0be838307d2088c12c85a917ee1acc592814b093a4a2c0ad8adc84b32ee47c7421b86ea28cc09583fe817707ec0f1812901d202f40908407005e) (q (ReplayFast.packedGroup 6 0x6a40258053152e1f541969091211223bc7648199212a36f2029c0490cae012c029871504961b145228a4b06bd014e02f81130cae196c32291dd0dd60114205802d0352012c029805524b6425413b836b06be05d412281bd1542264c08b852f06760f6c4e48223234e236c3c484cd0d9d01563b98a7718da3b746fd83df013e165c2f28ede80a70c0402f404980be47743758045009607240898b851a3e05d40dc8053009240b472a84a31942067c81d8ecb02e636fc2e88c5f099d0126029805f23ba044c5c28d1f02ea06e43758045039201240c4819f00aa37f477284e9094624cc0b98d6480ab017c02291dd02262e1468f817503721f44375840b0d72283c0b9806500aa39b47378e7116f6353a02ac4a300a901967d48fa701262dec6c740558036017c022840b0c46056c4529073099e0972024c05300be47740898b851a3e05d40dc86eb008a102c016804b039239840328189033e3b5c507817320a601246e5405380be47740898b851a3e05d40dc86eb081600b40e480fb00a606240cf827d098637e47678ed1141e05cc00d845b0a223b4c02a8d6084fb2e140e4819f0a5a47740898d1f02ea06e4375840b005a012c507817307fa09f472d8e5d1a96396422e843b00ab202c02a427d894649b451b8dc280a703ec02f91dd02262e1468f817503721bac022804b0392394c0c4819f20623b240b98dbd0eae06940fa805281f7017c8ee8113170a347c0ba81b90dd6072407d8189033e13a40b9895d242e1dd20dcc53b213d03ee02f86eb0816012c0e48189033e283c07d8173065a3b6c76f8edd044e358a0b9cd1f02e5067e8ee8113170a347c0ba86eb081600b484a827d09e618d40cf8245043a07120c4cca100bd05ce12d83770f8e05ca02ac29503ea146c835805482b7006c01685c70f2e08e4162835281f714ec45482f70e42110c4688ab281cb12840ce409980361dd202fc161009603ec02f902f0132192432b904309424a1432191031146133c6e08b5d207237cc2ff92b31d99026607d805f009640bc0168b851cae06245ae8dc100ce19ac76680e50946020c00d882510be167c40984bb0a3602640ad870a83132e1472b8083003640e40c481b91686410a0c4d03912ba3b3207dc16101f6017c016804b031234a41de83ef0e2a092c1198255005a02c417681bf03ce27fa1f7c02d1a52196c5ae804b034a138c1d243bd8cae2d746de8ec9206207d432189ff04aa470455a81a4831303ec033805f01f610241de8c3b16ba012c5c281a5074a2d740258b85034a138a07dc3bd00be03ec1f7865b0cae0d740c443ef805a2e140dc81890fca0bdc11c83ef1caa020c251835287df12840c687d91cb2020c236418983123954078903c8313063482380f11cb103ee1de805f01f6195c0c4865707de092c0e98a69121e3e3207dc3bd00be2e1407d83ef8a5a0fb40c4c1891d950fb64ae88f31ca903ee68f81af01f50ef6025805f1e610e969758ed08727060c4dd439181e61d9a0c4c18d1d9d017e0c4802d00be012c1c883a5077a34a425e8b5d06e60e4a1d2d05b06062d746e68a63074a415a1dec39103120724125835515b10e4602f8409009640240168b5d1a5206247a083b7049608cc12a8f55072235f21dbc37301790e4e321868d2382359a1b9c01b002e35420c4c05f005a2d741b98d2903122e145d685b50cae0e4a0c4c05f03120dcc5ae840900960ef41f68c3b076d0fb69828422877b062401683731a52102461d801725d61fcc98280871df1062601683731a522d74204866f20123ae40c485b507270e4c4878d708727005c1c9418996ba06241c983b792aa14942af8d548727255429289670d1a11840438ef28313006c00b81891aa90dce5ae804b06e62e14125865706bd0dce1b98409005a012c851839286e70dcc5ae802d0096108c18183b7185e0c0c3b98c451ba2027c20d86571b9d0ede0098a631cca0e9632b841a86e72d74204802d00964024694837304960d7e119825506bd0dce1b983938fe60e3e04387b686e72d741b98d4d07be165c2d289b70702068a1b9c0131c210d7e0e4921913fd083e0fa846103f1017e02f8f4b00be012c79f820f0496074c4878f04841f012c79f81cf8abe384a03fc04b1e7d017e02f804b00fe2e143248f4114d22e547458b6f1af901fe02f804b1e8201fc9788e1480ff017c03f855f1ce5017e03f802d041e2eb43f282f70472017c25081cf031a385a0e7c08306a5017e36f82f7166e079c016805f00963d1c0e787d486a7006c23687e2843b1534114420f80fe012c1078353043a3d1c7a18f450606262a107c07f041e0d4e0c6835286bb092c4c143539eba1494321895b082a123c21c885e841f012c1a9804b005a3a1c3ea835d00661fb4107435d839248640e743539e8a1bdc1b3850308f1083e68f820f04b50c5652583fe85fb292c5dd42bd949600fa0c6c45b168615cc000818c84b7347c15e8ccf07fd08fe1e58c6a80bf196c02f4195891624ba0c6c4150a0625aa0c4c52508f105ce4ec8794827300b486a81171826151c1ed86ad0e9504065bb89fe81f7078c17e407f835e195c68f81e31489017e181806d0aa211cc28d89290e69012e02f80a3009634d432e80370dd6449c29c802f080e42544c9827724b60b5c11989e50319012e02f80a3009600dc033805f0146) (ReplayFast.packedGroup 6 0xb4029864705820dbc1b181d522ee14241ff4053805a00fc17387df1a3e071c0e280c903aa09141ff836f00be0b0402e9192807f00fc024804b0392014c036806b0c92195c3fe814d049603860ad873880d72e1468f806d005a014c01f804b01921e8c0ba825b006608dc1e380e101b212ec0a58b3705ee01ac0ea414b82961f5484884410aa2243c786417580da032468f802d0096017c17b81750295017e02f81d482eb347c036804900a603243d1823707060f1c016803f009605d42e680df0976062413e41758c6218dc0ba40c9805a0bb42a681c480db014c016806d04961d9c0ce864904660324007419d849600b40b28c8b1a3e33143fd406d80a600fc024804b00da053632d8657235a052c32188a3029a062641285d9033e33dc7b3406d80a6347c0368173999e0972036c02d00a6012c0e480f900da06740a58b3705ee0b6c1a285d5023905360d2872c81f3347c0d781e280a7012401681c900a6192432b814d01f2092c5e8873905e6056c4d8805d037d053607780f904961d9c2bf823314120a6418a83b881f3014c32d804b0296014c32b803f01f220942ec90c519623d7a0a5c6670b3e384a09ccdbf2076083c32140f98faa424438b40ef84922fca029cb8500a604dc00d817280a7052c68f802d0392014c0778321038a071c0ea829d0a9a03e410e413789d21fca07cc661144e07ea077c05305da0bdc1628d1f00962e140d180b101de0e9430c877481df10cc15890b50fe9014e036802d026e0714190803f02020d1408e88250c86146c24780f907da014a036c02d026e07140f383211a3e00fc025849b035e0d1408e851b00da06940258049005a03bc0c4845b24f61d62036c06d0846255209bc02d1a3e0bb424d403f805a00fc09b909500661934324864f04b6333c1398233046e289c1e183c70e8e1d3c070858708ed04de01f8049009604dc082c07b020a06ec32b865b0c92191c322802d001e04e40a641bb805a0fc409582d3149504e611f821306320ffc09c824918e9041617981bd0e7101ee32d8649005a003c11882130376094410b812b11a2132431b858b00f628cc08242518cae196c323864504a208fe1e9823e84a3195c32d86470c8a0c641ff8167027106ee109802d0cb631fc11982370452086c0dd812b11a2132431b858b020a01ea118c2ed05e606e60588228826f00fc0168d1f04b6333c09b8c7103f2071a09bc03f04b6012417b8275058a08dc1a687d9104a23a443e82b1026d05ce6f881b91c25052e6678100826f05cc79c406187ae05640a987cd0bcd00fe024802d0096072401f813702960a1432b8061029a09cc128826304621e8a0a6c02d0cae31fc119823704960e0c1e18ce103a9018601f8277007e052c0e4804b00920a1401686570c8a04dc11982370496053425d827f00c2199a0a6c6cb15020f64318863701be151c0a6811e850b00b409b8321038a071c68f828503aa15343d18a27046e18ec53f9140850b347c01681c7038a0c8412e81af068a0474264851b0c6e2a0413b86690d9612ec13fc061033a2552030ccb100c235fa0a5c03f05da0bcc3d1814b037a08ca0a5c2ed007e0bcc3d182c5009208dc1198a27069a209443e82b10cd2052c25d827d05563d4a13ec0611aed09763d18229890a08ca0f1c7a303c60adc1ff403f807e1924114425187e20e0c41181d507b60cec441423184922992114c02d039244ea111cc13099107ee0a58c9d22810406016827e807f0724016803f038e071414e81e7064204042a6821d17de198c4ff83e104aa0bec3e586c90daa040c34a81fb09ad04060e48049005a00fc0e38137038a079c0258101035e0d1426489ff0c6e327412a8a81050d040601681c503ce2fbc1ba8100807f0bb4179803f037a2eea0bac54702ea235a0d1cc81034500fe17982ed007e088c024802d039208c41f581f90452070a118c0b107060ffc1228230844700b424d41f9816219a43e5814b15821b220dcc4e912b900fe17982ed05ee0124016804b0392078c1ff803f03f206e419288f51e9d06e60f183ff03720bec14283cb05a2190c20d81a523820e920fcc66306ea003c3278235046e289c1e883cb0e8e1d3c0ac876125bd06e616281e307fe209443e866301621f2c364814b0daa12ec26b80610c2a07ec1eb8751069a1c04343419f9b024b5c7b1419d8036005c6a7413785ee2cdc3f2865b005a1b7422781368313371c22e81f90c8505ce5248f3c82b700b41f983f105e60944532413785b6110c1a382ae81f7128c94a40b38106122202fcc9b0e0d0156041861e80a7167c6fe404980be0a3402f91dd0dd6011402580490cb6014c0898055205a3e3425080890dea165c28b91a70db614bc30780b280ab00b407d824b104608cc1a6825500a903ee024805300be044c32b865b23ba0114205802d00961f5432189211146230c07d8137212a3d346868d7a826f1284375804509d212642cb8517234e1b6c28d85490f66107400d8e6f1cda4a643e08e7081f71f5449086570cb601148288e61209e129c7738597234e1b6c2a487b325321f04829409f810604da029c04900a6017c08986eb008a072404987690e2a092c11980b104ee0af2049c4a10cae102c24b832d033a019427481371c01019632b802d212a35fa02aca571049014e02486570c8a017c375840b005a))))) (q (q (q (ReplayFast.packedGroup 6 0xd44898804b011200fc28081b7032e2bb41ca8fe4832f243c71b407b807e00dc0cc807a831f102c0c5407b831e1ba401f807b033a065c71d419d833a004c0418774833b00fc37489d1027e185c4fc806317ee390a03dc18f063600fc3348e3900f638f20c7c18f007e00dc0ccc6c50646496a0cbc083006e274413b813f1ee244c47ee81b715d9063e01f818f010600dc37481971b46030c4e881c1069e2bb47ee4197807e00dc374840b013e012c5b78d9e831f00dc3748e3b1a8e27444c1827724b600cc1b7839d032e48fa0c4c04b1af105ee2d18ffa82eb12a4604809a82e720944288563253a127422a889682b71494182414d806e005c00d81e48297059401382df09e5050e06380f7214e055209cc01d03de144442887f9238e06ca09bccf71c8504a601b840d08b628b49598e3c8237424c85683ab13d6133436c411183de17cc9794101873e2932068c7d507c2424484481e7210601dc12a845501a103e6205853b05d60c9c08d8b6f0b2a05ea005c6df0cb6491c005921301f22d8452240f9848a0a5c0e140e5842e0bba02ac4a308ba0152070c8af10e902f63238b848133198432b821510021b5c63e869e80f720943ec87d50ff2239c03d40938f32050c3ec407ba1220662032c371058501260fa845f180900fe01f804908560b9c07383c300ca1f7c10981bb2399019601f804908560b9c073802d0fbe017409b40498092019401f804500fd0196025803f00ca01ec205802d212a01247438647065a00fa03dcb8500ca012401f840b005a4254025864311863a1c02586a91c21012603d8065007e011402480bd208202641258a4b012608ec7c640998132012403d803f008a02f482087f511fa196c81e865720764a1489288f90c86228c3cc8cff19fa191c0d48e550036167c25484190a3621c43578517047a19dc33d85970dfe20548bc83e0817b019401f840b005a425404c86570c8e01ec19680e51d9d02665c28065199e01ec01f8045009200b468f80992082395424d82d91f190266024807b005a00fc0328ccf0816425468f849b09d2190c46180991cbe37e43598e2280f7019401f840b009201ec1258ae51496024c07c8738812703bc0dc407b80ca00fc205802d212a01ec321803f008a384c00d83f71d1101ee03d80650cb6191c01f80930c86230c01f840b005a425402480ef017a08e417e407b80ca012401f80e11a3e0e3403d40e18c86230c451882510fa00b412d803f0816425402480bd0472071c0e18111058a079c4ff8255174203845bf894d1c3903867048a711e1102f625083091be23a3c56d8e9280f714ec33e406580ca012c798803f005a01ec03280450202195c05e80e1027104060e4803f081600b40948065008a003c0248101207a410431a8b85047219cc72a41019a3e072401f802d0252019402487d711f22f3411c8b951b8a09a46e440e18c8e125c6bb4065839200fc205807b0252012407086570202012c0d486430a4e01946bc84e7153501960168643017a195c01f804500ca3d341078d7a80cb190c45187d52122191c01f840b18f2125c0324129831e12fa070c129007e102c022804b01c23cfc6bc8f451e86089c8fd8f4681c32e1403d802d0096149c32188a301c20bb40a581c48253209443e8d1f00f606bc3d1812906424a941684129835e01ec070c02d104a21f468f87a301c2017c16292c481c3347c12e40c98bc232fa03dc03f039200b4036c045081644ea029c40b139500fe0e480c900da191c01f87df05ce0b0415f82130376038201fc04b007e3d04025803f1e6201b40258049007e196c029806d01922d74025803f005a192484a807b104a17647a3410597b23d22064c02d019200fc024804b039201b43248657020204147a041018496208c5e8815b04661c642e28100820b012c01f8049020901b65c2804b007e3d0401f806c820b3d246bc844d1c2101b602580491e920e5470840539e8a3c0c49e8f48807f072401f87df05ce014c10981bb00da191c16082bf01c30dbc191831e80db00b401f805305ce096c0e2836f03ce090c15d4053805a032401fc049005a014c01f824b01c201b43248739001e03e64d8805712d1038601f824b00a601240e480e100db2e1401fc053007e012470a8f5b06fa3c1a029c05300da02ae8d68d1f02e501b60e480ef005a014c5ae8049009602ac32d8105063a06e41768217025601b41a540ab805a014c07780aa80a700b4025805304962eb408081650afe067405e90d5022e163c3634053805a00fc0298d29076d014e029803f0cae06a459f8e1525e23d5205ec1bd05da04a2029c03f005a014c07c83730392190c45180bd038a0b6c0a5c3450592047205ecd1f05da0972029c03f06e602f401fc03f00a6043401680c985ce01743ef80c90c8e0b0415f813786c6075419d805e819300b4173805d0fbe347c064805e80a700fc5ae802d1a5201240e480530496040409b80e18cae038209bcb8500a50406125857f0ece01ae1dc823280a7014c01f865b16ba0124025806b0a4a141c8eb406d8692143c2644053807e2d740168d2900a6012c0d1813680d71f6484d8ca905c9014e01f802d16ba040417681c5068a047428d87d9213632a48ff403f805a00fc173805300bb0c8412587110c8e195c0df8a0904660afc19c90a1228d014e01f82e70fbe) (q (ReplayFast.packedGroup 6 0x1dcc033898304ee496c11c8af3069a0d440448129022a128486e8fed0cd21f0452386cf0da212ec4af4129807e028c01b925b069a019c16b90dd1fd9036e0338036811f012c770405180963d2201ec03d009619b43358f2500a219a45aa405180a200f4322922480e301c410c4051828e012c01ec03d011e3d0201ec03d011e051201ec08f01b619ac01e8051022b00fc7ed80a320a9014601e808f01b600fc028818b1fc9014601e808f01b6028c7a4403d8cd600f406d808f022a014441287f9029207bc0c7924d0251052601f8fdb1a2a0d42094cf8b1a2a40b2028c08f01b619ac32589d1104a1764028902c822b023c06d803f0cd619a4330864b20ae41848278fdf0146418c08a8f9d13a2052481841159a2a415a047c08f0cc23d5406d808f02522c8c04780db007e193401b814d022a036c01f8661011e3fc43358fe7025207ca0a6c669011e036c01f8ff50cc23fc43358fe71b46448c3ea4129807e007478c408f81b600fc334864d011e04a400e884d07424acc01b41298252023c06d803f0cd219840a6818d1ff1053606d8129011e19a4330848d1ebd04a604780db007e19ac33486610c9a05347f68b2320e5023e06d803f0cd61934094814d033a028c01b827719262bcc7e8808f011210a20cec66b01b600fc32681290cc206747f480371fde496c5b785a3104a0d346d087f90faa293c0fa846123c223bc3958682833b4c14335803f0c9a0534330864b033a40ec4e8864303ee3e9a0cec03f0c9a0534591418fa61a33ea0a6c01d029904a62a880db007e19ac330864d0c9615cc09480a3033a4c144e8818e833b49ec4878fb8831f49ec824412994ce11742af812882b7056c3f9418b807e00dc325925b075a324c1a688ff1f9d056e2a883b0827b06347c140db81b604f4334866d031e056c330818b0aa20634812418b82b619a4330866d0c8a067c5c285730422062c7e38381003a06720cfc19f0cda4bc4706419f8cd219843368211031639341c0801b033b496c33c8ec0831f19b409e890f1e45062e812927b204d04f63369011027a19b4808803d003600747258bad03c104f6336866b203219845a1901c807b00f409e81478cda3c9a09ec03d027a051c0adc66d1e45051e33486610cda1934322814725d6006c00e801702b639341978e4e82b72f445c280370066366a0a3c6690cda40a433085f7204504f601e80db8cd619b4792403d8cd600f479f87d5027a00f401f8fe10146419c330905f0cd241947a0820b01b504f601e8f41027a198401f8fdf0146418c33490610c96209468a887d1f3a1ffc4e89030827b00f401f8f15007a04f40a2c6691e8d04f60f780a3007a05147a480db807a3d04028c64b1e62274468a8f02807b198401f866b0cd200f4028906d20fa41ec7f9845b03de1f643ea88e70661014601e866b1e9e19a43308f5d08b6299c01f8b8d1ff900f601e80510ef2149401f866b0cd200dc06d8fed052a368463992e081b700fc334845b0aae3082028c03d0cd619347a5803f08b6014432188a30962036c01b8115a56638ea06dc45b003a288c5884051807e47f43ae403d807a19847aa403d8cd619847a686610cd23d7c33091b30ef200fc326803716de3692004c0091e223c9406d80511e522d7401e8d7500ce0604741813d1e5500267928b5d1aea036c32e80451e4e00247978b851c1a147c25380671d061a9c498823903a63bfa06dc0db1e46131479280451e4e04549758f2a822b12845ae8d75005a2eb43f28d291c1a08e43538e8281b73c947888b5d022a3cbc7888f23007a19bc2508b5d1aea13140228f271142459c2078067167a036a08acf23098a3c940228f27114235d406b803d1e561b742508067226e036e7418b5b010e4c1a004cf25008a3c9c45080d71e56036c32c81151e2219ac0338b8512b2002208ac1470079036e26280511e56062c847801504323c4206bc15b01b6000406b40db81b6383404181150cba088478840db80563c94694828a81af131406d80d682b733dc79141158b4604540ad8f22822b020c06bc77301ad036e32286470cba195432c8f111e523cac32188af11a6209442881151e4e168c621834d031e3c9406d846b05820e146ba418f8b461bdc92d8e82822b22840228539224e145479285970a920cb41ef90af1d0638349598d7481af3cbc01781151e4a063c7938539233a2e2c22a849d01ad063e15c8f2e822b00bc022865f1e4d036e5ae8d751e42014479480db005e190c2f68f110cba34a474191c1170a147a06dc0511e56301c84786591e42086478880db007901460338469112201147938e83010e01446ba86550022005428f919d022a3c420c5cf2b211e35d2060c6c50181016e36281fd064608d411b919504ea016a060c98324b609348e8407b80f6012c060818b007e1b14374866913a2011c2d2893510d6004428d8323139a0e620c5c6e90cd2274401f804702fe24d2060c07b009619a401f86e913a2011c04480c10e3a063c334803f0dd22744023804b01821b4c49a40c180960304362818b0646049a0c5c0c10dd219a401f89d1008e022405187f30dd2274400e818f02fa013c0c5905d20b21eb43cc89da818319a401f86e913a2011c04487750dd2004406082a30816425419682d4832f0cf4365407b80f600fc01b8199007e00dc37489d104ee) (ReplayFast.packedGroup 6 0x10247a88f671e8e3c7422c8f5880f7025c03d804f0816018403b81c5063a10242b48407016a03647998f171e7e0c0c0b981ad0d0903662a889ab060649ec79e40b5812e013c205806108123d2c87480d0812f013c205806100ee071418e84090ad200dc04b89ab016a3cec20584091d0a036479a40b5881202d445e81010aa20db43f941018816101c2048f4b1e8203ce5348e8a816b102c2048f511d223d9c5ec8f58812f102c2048097016a0c0c1aa8f511d2224247b340b58816102405a91d321d2036679991b11e7902d62058409208a40fc8258bd91da5025e2058407081228fc79d83551ea23a447b382930f5501ee027840b00c201dc0e2831d081215a4203864d008e05f403d80370112042c4d789d3147e3cec1aa890f1e8d01ee00680f302022b2a03bc1bb00ee01ec080909280f701dc0dd83e7086101de0dd807706f20e4a03bc1bb01e6003403b810101b901de0dd807709da0eaa03bc1bb00ee101c1f984eb02de12ba03bc1bb072204d407980b70ee607140278061063a101c204864d00820ffc135829d05420a9c03b86c902ca0eac08d812d03a20be423f87850de619d44b7815f12f225dc0e5897a80c30034083809700c200dc07980d903062bcc0e2804f062e03cc00f807a80c3025c083804f038a003400f80a300c203cc06c8183062e01ee0b5807b06ad018604b804f038a018418b8165196901860518097020e102c32784090c9a007c90e8061016a04920b5c16b02da07720b5c40b0c9e19340c340b58816193c326816b02a605541ce80b50bba061e2dc856d0c0a1d3a030c40b0c9e1024326921d0146025c083837500c1025e0838187006e06ec04b41878816003432784090c9a03cc84980d903ae0f548794097809e041c3268097008d02fe044810a812f0224327864d030e1024205817d0e4e101c0c6823718820e0c1e487470e9e161c2b2860d017e469404b40bf934626344ef80bf139d041e027801f020206ec08383970161040600f87a3049a040411a4107820e093405841078c9a011c04482350e720e7c1cd80b5015a127401b840b02fa193408380468217102c2038afd012d041e2058407022e047c083851b0356025c00e861c80f705ac5008a4c809f07140ed804f00f6042a0e6c64f078a0734160407b9a4e0c7c204807a831b08dc6208233078626d2085c04f0c9e0b0c90782bf001a007c1b783ff01fa091c056823302160c32027c2dd07f2076c32681c7008e102c006864f003e0afc160833b067207840398037037605f40c6804f0b4a06ae4d389910356266a027c0890376102c20384090fe600740278ed906fe41320f0c1e103c70cec19c82a683c30f0c00f863d07fe0e7452641d7801a075a0edc1c51141075e1e583cd01b10746203801f02ae2b742ee84ed095d071e32789d080cb0f2c03241c58c9219345cc81928387278c0db4139807a1a92094cb3705ee15145c583a70b3504463af81b0811f1e1c01a407d8112044403e8035006e023c741411180fa00fc741866d0c862d341388e0724e6139c6b7408f95fa023a02cc0590dde01f4205813903863a0c01f8037038a018c0448111027e491c8cd8ee08223016409c81c31d0600fc0e2806302223a3c3778bf70b5212746218725069a04a41ac41c580b204e40e18e8302223a3c377879b009604a20bac24102e9070e1ee80348273070c09c8e82838701643778829006904e6088803f006e0164377840b108e1f643eb909b220604fc92389d104f6358c0ed84e924a9044602c86ef081649fa02cc0590222012c7414111806a4aec02cc1111d0600d41df81111d06016401a411180de070c17d81c5022204e20e2c1c50fe504461478110838b00fc01b801d25e63b6a0e1ce8f03921bbc09480e6822300fc01b87d921821bbc16a81111db64bfc7004139807e02240314129858a01f40948ee11d0600fc01b82c50806090403e80450816381c01f80371dd604e477b81db248d04a60228e83007e00dc3cc864301261f6441287d7108e22bc28d88e90ff244941488b290dfe165c2a4857918861df41a683b507120bec0948ed7087e07448418b810882136c23181e90fd222ca094c0930a360a442cb8c43069a0e2417d87d9104a1fe4860803f006e2c7c11c91e280fb070c01a9223008a01f40e180351dae04a40e181d7008a01f441286b10a3649644108e9c825300b420588b680fb01f409481c3006a1bac414809f169a3802094c07d03861bac01a84710252075a03ec1c3006a1a2c32e807d0b2e00d41ef8b4d1bf501f601a868b0cba1bac4148edb0cda253c76e85e5234e3b7c2a4898b0c720bec03e8d6283873a0c0ddc03f014600da0dbc20515ad06963e5818e824712ec091844883470b14163419f80c6067601e8046831f064c6198271046e1aec3368d17097106360bc81168317012c6e5414d8466073411a41478b86051a0a4c2411c91051e3ee836b153904a664384fb170a07c2070c1290187028c01f8037130609dc061840b01c2291c278897f05361b5c64285e50d1218b42ac852a81c300fc051803724b60d3401f90dd1e39030e01f80a3006e09dc579835124b60d3407082ff01850386051803f007a00dc92d837704ee31044c186e50f82291c14d86cf0dae12ec1298a450e7a1d8c2a4874701c211020a2c04b1e2904a601f80a3006e))) (q (ReplayFast.packedGroup 6 0x7c2a08057137605541c083750b7218a40368039003e151405a803500ae26ec1c0816502aa165c1a6851b004e013c0258193006e3a0c795808700c2127424c88bb1182440c474893f00d60b3c43b87030f324082035c815201901860b2805702aa00e400f8541006a26ec1c085b90c12181c31480612501015e027803917da00d40b285b500ae0dd45df862900d601b65e9865d17fe096c5f8406b809e00d401c8bed0b6a015c5df86150c2218a41b483e3003e151405a819301a2018403582f9021628ca035c01f007215fc213804f0a8a00d45f6805706d202d4013840702ca0fe40f5821b06861d24378803d248e342a030c04f007200d45f685b500ae091c141401f80722fb405a820913d60d0400f8a8f0216111443f824d0ea5007e10489eb0682013c4dd836906ea0ffc07e82470ece007c035404f807200d40b2802700e6013c036815500c213bc2a088d680db00d401c8bed009e015c1b48445004e059412c80b5030a031c2f78bd30ea501860308039006a013c013816504b205542dc86070c12037c07a810280c300d401c8bed009e015c11685c4809f00e45f68af30702034c4dd4039806a05940138061041228cc01c85b515e61c541c087a3171226ec17885af019a151c0578637095d00e60308a33041202d40b28027009e023c048836906ea00e431785e30bb6150c057857f01fa05545e3822d07fe033c1a180f3014a02b201cc06d00c20824047809106ea0da405a802700720344519803502ca091c11683ff06860bc42a386370c4e2bac27784af02aa02bc06380cf17a2193432783330d9d023e0278061041200d40b2802713f603b4080404f80c228cc104803502ca00340398ae5072e015c1ba808f020e151c178804e811f18942ed8b7880c300d4030800d00e62b9400f812b0b6a0e5c047805680c300d40b2802700c216d40768b790b7213bc4fd88d6814b2a049178b3a812300d45c489bb0bb609ba030ca2f014a091c01a8165004e018427780b911ad018606a8061014a091c548824d0b2a05940138b8902aa0dd4116818507fe0d0409789eb012203fc05780f7019e2a0405640ff9a5a48bc0564091a46e009c07980af01222f7420284f70d4503ce91b80f7018e12045e8864d0c921a8205cc5db0b7218a430586070c120a0c4dd40a582ca009c2bf80b9014903560b28027049615fc05c801f014b12bc048c62f0bc6235a030c165004e064c01c85c30496007c0f54035814a2e240138165247e018429a852f006a050c0578091030a101427b80d301aa0e04056c6cd23ce1b2a052c0350122054492d4091804e059491f80610a6a14bc01a8143015e02b44dd8155021208b406f403580c214bc29a802702ca16dc01a80f3012202bc07e80ff080a16cc5438b8902aa0f9430a82828123018401a85350a7203cc0528091095e18a408d922a812314ec29780b502ca26ec0aa839d0b661664123821b021e024208dc11b045a26ea08dc9130c5212ba079c0610a6a14e4036c57f017212ba01ac027006a01b205ec2390805023e1238466806b009c205808f006a018429785350a7205940768405049602e63b384f90afd0186013923f016a02e4079806102ca082445484f302661b841c3841713d60d045478605008a15ac4de801f048e0e5c0fc83fe817305941258bd3017a15fc6db8b1d142502d605a80b8821705940138767003e031c0f5914107d62ae2083c62f0c4e04062dc8b7881fb059401380af053e15fa02bc165004e2e244dd860b0b7218bc2ed85dd041202bc02b88d681730594301837b04ca26ec30585b90bb6177410489eb0afe0d04171824707fe159c59840b58dde059405c840b17a202d414740f393d608241a0840b17a2052c3a991610736114200fc76700ae007a06cc233046a0da405840618ea605944f583e707360182068c165196a0c5c19d8337146502fe6ba88a116dd02ee0448bae816b0d943cd837b05ba26d4228409787fe091c0a6405d834e08ba014c02905ce017203dc1af037101e632b80bb025101de075825280eb1dac11b4073801a4aca00fc01f001a003a030c1571792054a006c649170a0032027c3ff01fa091c3b3400d83b6007c030804f00f601d41fc840b001a193c204864d00e61d2c127908b0d5a135c8bf81310fb6079c10f89ff04aa27f2039c01f00c2003419b833b067201e48738061003e003419d833900f2115417d80770816102432680730a92159442e825521dd01ce00680610676007c19c807301fe013c03a807b066e06ec01b864f0c9a1d144688a33022e058c0238307017e06aa03bc01f00c2013c03a81bb001a01dc19b833b067201e4873801f00ea01dc19d800d067201cc07f8079066e01ec01b864f0c9a02d43a2800d003e01cc07f840b08122344519811702c6025a05ac409006e102c3568aab1466045c04bc325060e06aa03bc07700f700342038409068e0d243b2876316f901de205800d0c9e1024326874b049e1ab42b285890b062d4203ac40b0c9e1024326807703c61d2c12785650b0a01d203bc34706920a9a027c07708160714027831d080e102403d8f4b1e8243a406880f280f7102c20485690c9a01ec7998f170606028c5ce86851ea61fd41a6835b058a43b4386804680f7154406c89ab0146290a03bcf1d0146025a030c06100ee01ec04bc40b080e) (q (ReplayFast.packedGroup 6 0x1974018804f00c2004c4ca82cb011a3e1c5078f2e80c319745c28060809f19745c28043009e01860598e20809f002420380310cba010c03089951b12129c84a804e80c319745c280611d060d3c28f4061806219742fa80088087008403180130086003c788800904be3a0c1a7806080c70024010808300ae1e947414057945e023479740438042020c02180af0fe5010e01080830116002491687f310c20e2c26180ab1d0500ee2928643114623d40ca8cb0801f003c00c8021001e005400e81a90012067c2d286f71d063c8c1a78d74801f06a4007802f926a067a007c00f005e28bc741402f801e180c1c081d31e5600242e08601067e402a007c1a9001e190c49a819f09ce008600f8e0c801f3cbc2d180090dee02fc74140098012003c791804d018e324c04880a91e55003e0048021001e026c00e803b1d06021c02684a10f3e100400f80570085003e0318021001e1004017882f1e4500be010800f08020134004802f00d1018e0268009032201ea02bc04d0042165c2d18f2f03a60e04553816702ad003e0048409001e008402b8f2f03a60e04031859702ae029c1d48aa680c7002402680671d0600ac01e8409001e00442c64057801201340338e83005600f4204800f00221c6a026c02b1e4d0086004804d00563c8c0d4807b021a36cc00b8020809b002408680091b6e00c46948e830cba00ac0268db31c96347c5e682390d7d01360268f2f02c2031a026c009006234a42298e828043019c145400980ae403c25080211efe00ac80c8057201e00240268e49175a02747e1404da0320b84449402180ae403c00f8e490106018c01680211f8636c43ec880d2182426c02684b080c7018c02b900f003e3924251808300ea3f0c3ec814908d901d60318057201e007c72484a3010600243f2823906a5018e02b900f00120b1417882eb05ee0bd48028fc301b202c403a40578012166c5148545005e13d402b801f032212d42f5811909ba047a02bc02b203200246039005145212740178f7f027202245ef8eb311263cbc460805706b620dc029c2c50f51002601590191e5600248028c93012100ae0228f2500a600ac04a8f2b0126018c74189830142029479740638056018c02984c30132289480940a58472092c56d8e4681432094049802b00c6010402986eb02260cb47be8e830112260c003824b071502662618087012600ac02991f701ed024e04a8f2b0056014c7e080991d060cb437b83670dd61bbc2cb85491e5e400c28982cf0a36024a04cc0951e5600ac029882510fa3f0492d834d17d2400c37789d119263df41308f2e812b00ac031804100a6011404a86450ca6196c80984831f820ba41128c1108be026411c81b113e2212425d84c311de3a0c3408277194d02664c18ae91d06260439488a70d5633e204ac6e10056018c02080530816491c80980951f820ba460881110472260c74184c3144902560318053005601045c28e4707164292015c0630082025406486eb0056145c28c8099099a135476140998dd6145c298827713060ad492d839d1d5e102c04c87c5075e003c06e803115e10266665878c80571bac09f82771306496c2cb87890b6203fc2a4850d0c421a4c04480a509761b3c04c802b0c8a1e2c0509172814b444c220402b84ee260c92d86cd01320a8401580a481ff1bac4f940c980c6025413b925b0082190c4578539005e032432586470dce467422a843d087e12ec2a486cf077649e2064c02f0a72449c4c98515029e032204cc6cd07b2054406f4095812a3a0a031c05300c6026407f80531e4503fe74180250eed02667418daf012b1cbc23d406380a6102c4c1806304961ff404a8dae80c7496c1a6805305be36bc6cd8eaf1e56209443e8be91b5a1bbc4e88c930bbd014e5ca8a691d060b7c4c1840d00c6366c125838b00a5018e00e805394d23a0c16f8053168636d2029ca691d060b7c02980631b35014e3308a0314d23a0c16f925b13060e740298099035e06e452284a10621018e3308a0314d23a0c16f8983047206a420182c514821bbc4e8890300c608ec79740fd8ffa3a0a07bce47094e218207ad1250f0502160428afc80d7006c043806a81e7022432040cf819e08a204cc3f9013103c6317828081db1f740c940e5807e0d4204dc09b2411035e75781388047008c072409b816e00da026c09b009a319206ac02b0eed02ce49a801109a1027600e879e80f73c8c03d8d29005a3c8c03d8d290042366c0138e330076128c04e8665016502761d98fc680f700dc06a824b1d0608e41248b5d079e0d8404380d70512470400387eb12162314407819b00f6352435a809d01e2057a03dc6a7126601ec72640d7879e0d843cf40d5806e3a0c06a80d7002e021c3f28f2b0a4a0d8430e40d796ba352407887e51e5503569888d75002e12843cf8e83010e20ec88180371266066c8fb8f8303a6409a040c0190101034e311882481a33acc87b87f6819f092423740cd818e3cbc7418f2723623cb2063c0091e4102e60228f3280d3022403440b59d06170480a84c3015e021c3d08ccd081e405a057c01f054902b62a88eb3170a48b2048c0d71e5d023e05d87f280db36745ae8fd080d7128c1564061807e35d202bd00502423dfa027cc831d0500e62d187551ca900d613b80ad01bd003600688b6803f00d40b28039009e) (ReplayFast.packedGroup 6 0x3a021c0050096009c01f801f0546010c0d94045800a012c2058b6f1d0d010e013800503da062201dc027059e00ec018800500963d1a01dc92b000900d67488b6f1b0500c65548026803700140258031000a009c3ec90c1006a0b3c19a8027006200d4002804501460cac00e8f530196006a01ac0451e9e0014013803f008a1b84195801d0fe6027c0448035033d006e01880451af6384c00f801a806b007c7094031806202e4002804b000a009c0228f4d1e7e07bc8e54031800a00c405c804b000a00fc01a819f0112009c05180451ea63cfc2d4896a806b1bbc0028027039201140158b19058a0cdc79f831f00ca02f45d040339186228c013801d24a900c633186e721be009c3738005007e011432188a3118602e484e8f3f033e00740449254805f06d42169082805b198419e86c880571bbc3cd400f800a009c0518e69001e3752014c0591d91009e002803f028a001401f8037005209dc620898308162dbc01580270186094c250829f054200d425d8a371ae5009e2068005007e00dc2058b6f00560a8c01480271b3a015471a402b800a00fc01b840b16de007c0cf8005081a00fc19489348053001401f8140804f001401f80370dde09dc92d898313a2009c002803f008a00a471c83c100963f6a014c005007e1bbc4e8819f011200dc13b8c411306324c205802100522dbc151802b0c8a2a2c09186ca805700a4002803f004200dc2058b6f054600ac3779085248e00b47f08d9f1fc601247ef402d800a00fc377849708e23692015c005007e03e401b4029800a00fc01b925b04ee1bbc4e88983004f03040fe802701e20b7410680e70676045c0bc80df0e120b32012c01d08e1008e59180048043012c002401b808a102c5b78e8901a63c12009c01f033d003e039800f000a00fc00f819f00e6001401f8037010a01f2007c00503763d22006c00517f61442005c36306de025a004c01d0fb2430412084a90b3e06d437d886c800f20b4002c007005a00142e18009001a092c00f80291a6207ac0b8800b05da051c39c400b800e092c00281bf14120802004c005000e00b400780090cb634ac5354009800a001c0078bcf0012002c007801b000e001401682070026092413881b9031e2ff41f487cf0c2618a4540401b800e008432e801a804300145e780068037001433880071892081c01685c30c8e004c124830f19c2088c08e4013800e00140df82031695003e0028007001600b400783f104062f140ea86450035003e0058007005a001400786451a3e06dc02f400f800e001453d8005000e002c016870700be0e7c076400b8012001400385c305da0bcc1ff826d0cda06941599273001e002c328400f800e0b9c17b82ed000a051c3784009800a001c2e1800f0616001c0168005001e206432280130012051c1f8820303aa006e19d92748013004c002800f0012038a009c007000a003c40c86470c8a170c08988dd031e09c41ff8201046e32940ef83bb153e1462007c00504da08cc003800507d2289c0c7400b805a033c11981bd00bd002600380050dde0b9c0e18704800f064c002c009001e0134002800b000e004c0008083010e3a0c039834f1c8e2d0c517925b13063934797836924f601dc7274013800e002c00280090056004c25d84c31d0600cc039925b04ee260c01e86cb01ba0da40cb82a109fe468a009c007001e004c32c802501ae00c4797401380160014057804d001e1e846668f2f0b2e1b7c51783810f2a0f8c0ac400780160014026800f0012004c7418037010e130c00d8021002a001c33c40219b72056c5978daf01ae3cba00dc04d0012002c0098e830986021c007818105d21e84666840f1e5d001e74184c3010e00dc00a80070f4233344528f2f0a06035c87f80b48027002c7888005009a35d400a805700420012005c0130016003c32d800500122e1400d8e8301de130c0dc8023071600bc01d8009098600140158daf08ae13f41c08c4a807700240058013001e196c5c2801b1d06130c00280ef0372008c035802f8716391c8d48d488037003c32d8b85001600140268277019e008c1c580571c19004e005800f0cb600140048083010e3a0c5c28277019e008c7238b951a91002e009800e800b0134017800f00360014797800901ae002c01d402f926a003c00d80130989006e0028f2f009a003c004819f01ae006c74184c51191006e00780051e5e035c01782e900e60a92002c01b001e0014009800f000a196c5c2802b00021dcc0be804d0b46002402183fb0dba44dc259922d1385010e0ad80ad1ef900c60268009080e013a002c011006201343b9800f0012067c0218005054a101c32c804fa12a08ac7414005800a003c0158073098a0604066404380220ba432c81811b72154406840318082006c00a8f11001e2eb4009838a8037003c3f9808901762eb40cf4005801e0014007855500360134791890f033d006e603800e800b00b4002401380f201c2007c04d0086003c788801301760d748ac401380863cac0098031009e2e140308f7d1c42006c0474061970a01841b08ab080c32e1413c8e46809f00243248657007616944878daf0dee03f201dc13d1ef900c600980431e5600240188657009e3df401d8f82809f002402085a5126a0e2c12589830dee3a0a018c0410026010c5c2838b011d004e0218009080e)))) (q (q (ReplayFast.packedGroup 5 0x19c5ae84e31ac100a671f80fb1ffd00962af8e34802f2e540098005007e001c06d40138052001401f8013004a0014014882f0c8600fc01b80731b42005c00f81f71edd00a60e7802580fe001200dc005001a009401f80b70036370481c8fd300e60d3c72b902f010600a200dc00d005e006c0068073069e398c253800d007e0d3c649905d24b60dec5fb819e805f003401f802f1fce375c00e807301d21fca017c00d007e00bc6d1807300662d4c71d81f31fe100ce006803d1306496c13b839d032e00b426a9080805f00fc57e8089232e067a014c64311461f5c47c880f03b205d2012c029004a00fc0178033006a00e41a78fcf014640da01cc03f1b3a028c6e44035801a15442d18b2f0976142c01e925b04ee1b3c467834d0f6603d2019c421232e00c6006803f033900be014802f00620d3c08a83951cc100c6014818a805f01cc0c54029805200ae01f890f002500a60128029005e353c015808309462a146ef402f807e243c0cf9197007e3674051802e8053009401f8029121e067c92d837b145e00be93d855f1cbd00a6015800d00520c943eb91031d6e243c713402b807e324c051806c8053009c01c9040804f071c5b74025804a2dbc1a7864f0c9a01cc01f8027206a3f8c4e881a1126a011a013c0730c9e193401f890f008e27442af8e5c804b00fc05b8dc7009600d46e9864d0c9e243c4e880468037012c6e6400f803e0a8a006c00d00de006c007800500963d1200dc00d0dde0014013801d003600ac58c82c505f6209442887f9005d006e002803f033e20bc013400d806200cc0078e8f1d5e3a1c0068027000a006c0188033001e3a3c370840b004a4c1474889e71d19003600d80310066003c74786e11d5e009c2058029003a003493f8ece8067003c00d8087098600cc196886110be1b84253903301aa396a019c01b004e130c043800f000a0cb442f86470dc21b9c3f988bd08f64192018c027081600c40028007007500c62058b6f004e006c20580310dc2009493f80071afd00c6013800f000e3602007c033000a00fc018819f001e009c00d80a308163cf42d486f71d0a001c5b78d7680670014013801b08161bbc0198847065a016401dcb6f031100ce00286ef007e00c40cf80890066190a018c027003600c401d86ef00562c641bd82dd058a0cb420180590472017201dc01f004e00c400780091c1d00c60078031000a012c0e482571e6100c6002804b001e00c43ec90c100860b140158f3080631b9c00d832d0089003e013801b000a00fc16787d9218200c401d86e7065a003c0cf80450085003e01880050096009c3fa90b5104a02243b8808104ce) (q (ReplayFast.packedGroup 4 0x4254004c1fd004e0734620815d046d000e00b800300120014154803f003a00dc011801b001a001401f8c93213a0704072803700e6243c3aa8e3a8047001401f803708122dba00ec025000a00fc417819e801300240118005007e324c250801c80130034002803f0046368c1bd801f024e35440048de2805300c40024025800a4b0c598823904aa100c0d18b868047008c2af8d42804700ac0024003802e000a00ec00d033e2fdc6f34003804a000c014802d003a0014011853315522554982851b14760b1470b8e1909ca386a016c02500520034001801d000a1dd40418e1480530094001801d104a001401f801f1042067a001c00d000a00fc01b898324b60e74033801304ee00f40018da300e638ec5a984a3010622347f881970976217a001c005007e03846b98005007e00dc033801300e600a400184a3010604ec0bd87548007390c71e85a300062d0a014c00d000a00fc01b807324b6243c072837513060e7413b803d032e00b426a87cf04a603ac014855f026d0096002803f005e00dc6ce8073004900be00680331306496c1ce8277000a007401e803f0c8620944618bfb005e370482180731cae25b40cb402f801a00140178013006600f401f855f121e011c01a801f1a9500d6002855f014601cc22c8e5e80670e8c742402f803a) (ReplayFast.packedGroup 3 0x1acc04386f70052165c4f081771d5a0312004c0030042004c0038e871926000c082400780420024007800d01160014001803f000e002c7ee831309a5003e00680090082004c0028c93000600fc00b8015003a07fc0078fdd0052016c68a83a0802f00340048005000600fc00b80071fb9005e00480050026000c01f8017000e3f8c92d80f306f600c200bc1fd000e000c002803f018238da005c0051926000c01f80071fc90026154801b001600245b7400b8552006c00586e9000a000c01f81990096367c6a682410c8620944d988511b1a05a40da400b8dd2001400b801d03fa002c612401d807e012c15140178022))) (q (ReplayFast.packedGroup 2 0xc7a0400b801a00840018f41004200a400f80050016028c001805102fe0234708400b800a012c004c005007e000c78a4007800e001402580031e61001e002800700ce000c010803f006e20b400487f300320fd2004c087071e4c446b14007801a001c0098c930006008432186c31186002482e8adf1db2) (q (ReplayFast.packedGroup 1 0x12c0048001126a002a000c0050096001405180031e920044000800d000e002c2d3835b104a190c435883910fa234c15880530a150036002804b001a) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39166 : (runProg 6 (evenMask 217) (s39166,get4 s39166 0) p39166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h37 h50 h51 h54 h57 h69 h73 h74 h75 h85 h101 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u37 Z2687 37) 49) 54)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s39166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,Z7566,(R u1 Z4 1)⟩,⟨Z1016,Z4843,Z1016,Z1016⟩,⟨(R u96 Z1656 96),Z5863,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),Z6895,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u1 Z199 1),Z3566,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z5164,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1866,Z6166,Z1866,Z1866⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7054 u11 11) u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z395,Z3799,Z395,Z395⟩,⟨Z1371,Z5370,Z1371,Z1371⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7296 u11 11) u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z749 u11 11),Z4169,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u85 Z1512 85),Z5684,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2261 48),(R (R Z6776 u11 11) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7416,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3394,Z7617,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1036,Z4932,Z1036,Z1036⟩,⟨Z1750,Z5960,Z1750,Z1750⟩,⟨(R u48 Z2466 48),Z6933,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z287,Z3635,Z287,Z287⟩,⟨(R u96 Z1242 96),Z5213,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u54 (R u37 Z1930 37) 54),(R (R Z6258 u11 11) u75 75),(R u54 (R u37 Z1930 37) 54),(R u54 (R u37 Z1930 37) 54)⟩,⟨Z2678,Z7076,Z2678,Z2678⟩⟩,⟨⟨Z565,Z3852,Z565,Z565⟩,⟨(R Z1412 u75 75),Z5408,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2141,Z6580,Z2141,Z2141⟩,⟨Z2996,(R (R Z7321 u11 11) u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4401,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1549 96),Z5727,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z6797,Z2311,Z2311⟩,⟨(R u54 Z3175 54),Z7451,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z7704,Z141⟩,⟨(R u54 Z1114 54),Z5065,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6032,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6957,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3666,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5263,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u37 Z1988 37),Z6305,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u119 Z2831 119),Z7101,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z628,Z3872,Z628,Z628⟩,⟨(R u96 Z1451 96),Z5480,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),Z6713,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3035,(R (R Z7355 u11 11) u75 75),Z3035,Z3035⟩⟩,⟨⟨(R Z931 u81 81),Z4601,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1582 32),Z5776,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2346 u101 101),Z6832,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u119 Z3248 119),Z7491,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z177,Z3512,Z7757,Z177⟩,⟨(R u85 Z1175 85),Z5122,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1834,(R (R Z6105 u11 11) u75 75),Z1834,Z1834⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6992,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3756,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1338,Z5306,Z1338,Z1338⟩,⟨(R u48 Z2041 48),Z6376,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),Z7136,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z695,Z3985,Z695,Z695⟩,⟨(R Z1490 u21 21),Z5595,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2232,Z6737,Z2232,Z2232⟩,⟨Z3086,(R (R Z7387 u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨(R Z985 u81 81),Z4712,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u32 Z1633 32),Z5815,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),Z6863,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7528,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7585,(R u65 Z19 65)⟩,⟨Z1021,Z4865,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5867,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2430 112),(R (R Z6917 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u32 Z1212 32),Z5173,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1870,(R (R Z6238 u11 11) u75 75),Z1870,Z1870⟩,⟨Z2665,(R (R Z7059 u11 11) u75 75),Z2665,Z2665⟩⟩,⟨⟨Z405,Z3813,Z405,Z405⟩,⟨(R Z1383 u11 11),Z5374,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6512,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2982,(R (R Z7301 u11 11) u75 75),Z2982,Z2982⟩⟩,⟨⟨(R Z772 u75 75),Z4212,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1521 32),Z5696,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z6780,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,Z7422,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z7630,(R u65 Z67 65)⟩,⟨Z1040,Z5028,Z1040,Z1040⟩,⟨Z1756,Z5969,Z1756,Z1756⟩,⟨(R u112 Z2474 112),Z6939,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z292,Z3644,Z292,Z292⟩,⟨Z1254,Z5236,Z1254,Z1254⟩,⟨(R u54 Z1943 54),(R (R Z6270 u11 11) u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2749 54),Z7082,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R Z591 u10 10),Z3857,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1420 32),Z5413,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,Z6596,Z2153,Z2153⟩,⟨Z3005,(R (R Z7326 u11 11) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z883,Z4480,Z883,Z883⟩,⟨(R u96 Z1559 96),Z5739,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u37 Z2315 37),Z6804,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3191,Z7458,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z158,Z3489,Z7722,Z158⟩,⟨(R u85 Z1126 85),Z5069,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1800,Z6046,Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z6962,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z332,Z3686,Z332,Z332⟩,⟨Z1311,Z5267,Z1311,Z1311⟩,⟨(R u119 Z2009 119),Z6313,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7118,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z640 u9 9),Z3878,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1458 96),Z5504,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,⟨Z3048,(R (R Z7361 u11 11) u75 75),Z3048,Z3048⟩⟩,⟨⟨Z936,Z4617,Z936,Z936⟩,⟨(R u96 Z1602 96),Z5786,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z6838,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3253,Z7498,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z183,Z3536,Z7768,Z183⟩,⟨(R u119 Z1181 119),Z5138,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7000,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z357,Z3761,Z357,Z357⟩,⟨Z1342,Z5317,Z1342,Z1342⟩,⟨(R u48 Z2048 48),Z6400,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2934 113),Z7143,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z704 74),Z4017,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1500 85),Z5643,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2239 u75 75),Z6742,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3093,Z7398,Z3093,Z3093⟩⟩,⟨⟨Z990,Z4721,Z990,Z990⟩,⟨(R u96 Z1644 96),Z5837,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6872,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3320,Z7533,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3378,Z7590,Z35⟩,⟨Z1025,Z4903,Z1025,Z1025⟩,⟨Z1727,Z5872,Z1727,Z1727⟩,⟨(R u112 Z2434 112),(R (R Z6922 u11 11) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z261,Z3615,Z261,Z261⟩,⟨(R u32 Z1219 32),Z5184,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1886 37),(R (R Z6243 u11 11) u75 75),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2670,(R (R Z7066 u11 11) u75 75),Z2670,Z2670⟩⟩,⟨⟨(R u74 Z502 74),Z3828,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1397,Z5386,Z1397,Z1397⟩,⟨Z2121,Z6536,Z2121,Z2121⟩,⟨Z2987,(R (R Z7307 u11 11) u75 75),Z2987,Z2987⟩⟩,⟨⟨Z777,Z4296,Z777,Z777⟩,⟨(R u32 Z1531 32),Z5704,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6786,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3155 u117 117),Z7438,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,Z7691,(R u65 Z71 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5057,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1761,Z5991,Z1761,Z1761⟩,⟨(R u112 Z2478 112),Z6945,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3651,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5253,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z1972 u101 101),(R (R Z6286 u11 11) u75 75),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7089,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z611,Z3861,Z611,Z611⟩,⟨(R u32 Z1430 32),Z5417,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z6648,Z2167,Z2167⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7343 u11 11) u75 75),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z906 u50 50),Z4505,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1574 32),Z5746,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z6809,Z2333,Z2333⟩,⟨(R Z3210 u118 118),Z7471,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3496,Z7738,(R Z162 u3 3)⟩,⟨Z1138,Z5077,Z1138,Z1138⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6970,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z336,Z3703,Z336,Z336⟩,⟨(R Z1328 u10 10),Z5282,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2021,Z6340,Z2021,Z2021⟩,⟨Z2840,Z7125,Z2840,Z2840⟩⟩,⟨⟨Z660,Z3882,Z660,Z660⟩,⟨Z1473,Z5526,Z1473,Z1473⟩,⟨Z2203,Z6724,Z2203,Z2203⟩,⟨Z3052,(R (R Z7368 u11 11) u75 75),Z3052,Z3052⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4673,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1606 96),Z5801,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z6845,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,Z7513,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3542,Z7781,Z187⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5143,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1852,Z6134,Z1852,Z1852⟩,⟨(R u113 Z2616 113),Z7007,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z379,Z3765,Z379,Z379⟩,⟨(R u74 Z1349 74),Z5353,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2064 112),Z6424,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2942,Z7156,Z2942,Z2942⟩⟩,⟨⟨(R u74 Z714 74),Z4101,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1504,Z5668,Z1504,Z1504⟩,⟨(R u48 Z2247 48),(R (R Z6764 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,Z7404,Z3104,Z3104⟩⟩,⟨⟨Z995,Z4751,Z995,Z995⟩,⟨(R u96 Z1648 96),Z5853,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R (R Z6885 u11 11) u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3324,Z7546,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3385,Z7598,(R u1 Z41 1)⟩,⟨Z1030,Z4913,Z1030,Z1030⟩,⟨(R (R Z1735 u33 33) u50 50),Z5942,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z6929 u11 11) u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z269,Z3619,Z269,Z269⟩,⟨(R u96 Z1235 96),Z5189,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R Z6251 u11 11) u75 75),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2674,Z7071,Z2674,Z2674⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3832,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1408,Z5394,Z1408,Z1408⟩,⟨(R Z2135 u73 73),Z6564,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2991,(R (R Z7313 u11 11) u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4349,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1535 32),Z5712,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2300 37),Z6792,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R u54 Z3163 54),Z7444,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3449,Z7698,(R u65 Z126 65)⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨Z1770,Z6017,Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z6950,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z308,Z3660,Z308,Z308⟩,⟨Z1293,Z5259,Z1293,Z1293⟩,⟨(R Z1976 u118 118),Z6296,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2821 119),Z7096,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z621,Z3866,Z621,Z621⟩,⟨(R u96 Z1444 96),Z5459,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2171 74),Z6670,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3026,(R (R Z7350 u11 11) u75 75),Z3026,Z3026⟩⟩,⟨⟨Z921,Z4569,Z921,Z921⟩,⟨(R u32 Z1578 32),Z5760,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u101 101),Z6816,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3233 u55 55),Z7478,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z173,Z3503,Z7751,Z173⟩,⟨(R (R Z1170 u21 21) u55 55),Z5103,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1820,Z6076,Z1820,Z1820⟩,⟨(R u113 Z2556 113),Z6986,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3715,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1333 u10 10),Z5298,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2032 48),Z6348,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2876 119),Z7130,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3886,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1482,Z5558,Z1482,Z1482⟩,⟨Z2218,Z6730,Z2218,Z2218⟩,⟨Z3075,(R (R Z7381 u11 11) u75 75),Z3075,Z3075⟩⟩,⟨⟨Z969,Z4701,Z969,Z969⟩,⟨(R u32 Z1627 32),Z5811,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),Z6850,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7521,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z191,Z3559,Z7796,Z191⟩,⟨Z1191,Z5147,Z1191,Z1191⟩,⟨Z1858,Z6148,Z1858,Z1858⟩,⟨Z2646,Z7025,Z2646,Z2646⟩⟩,⟨⟨Z385,Z3773,Z385,Z385⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨(R u112 Z2071 112),Z6446,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z7170,Z2962,Z2962⟩⟩,⟨⟨Z738,Z4136,Z738,Z738⟩,⟨Z1508,Z5677,Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R (R Z6769 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z7410,Z3115,Z3115⟩⟩,⟨⟨Z1010,Z4772,Z1010,Z1010⟩,⟨(R u96 Z1652 96),Z5858,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z6890,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3328,Z7555,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,Z7578,(R u1 Z6 1)⟩,⟨Z1017,Z4846,Z1017,Z1017⟩,⟨(R u96 Z1657 96),Z5864,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z6898,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3572,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1206 32),Z5166,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1867,Z6168,Z1867,Z1867⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7055 u11 11) u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z400,Z3800,Z400,Z400⟩,⟨Z1375,Z5371,Z1375,Z1375⟩,⟨Z2084,Z6506,Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7297 u11 11) u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4172,Z764,Z764⟩,⟨Z1515,Z5692,Z1515,Z1515⟩,⟨(R u112 Z2269 112),(R (R Z6777 u11 11) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7417,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,Z7620,(R u65 Z64 65)⟩,⟨Z1037,Z4996,Z1037,Z1037⟩,⟨Z1752,(R (R Z5965 u11 11) u75 75),Z1752,Z1752⟩,⟨(R u48 Z2471 48),Z6935,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z288,Z3639,Z288,Z288⟩,⟨(R u96 Z1244 96),Z5217,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u37 Z1931 37),(R (R Z6260 u11 11) u75 75),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2679,Z7079,Z2679,Z2679⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3854,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨Z1413,Z5409,Z1413,Z1413⟩,⟨Z2142,Z6589,Z2142,Z2142⟩,⟨Z2997,(R (R Z7322 u11 11) u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4404,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1556 96),Z5733,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2312 37),Z6799,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u54 Z3176 54),Z7452,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨Z152,Z3465,Z7712,Z152⟩,⟨(R Z1116 u21 21),Z5066,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1796,(R (R Z6038 u11 11) u75 75),Z1796,Z1796⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6958,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z3668,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5264,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u37 Z1990 37),Z6307,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u119 Z2832 119),Z7104,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z633,Z3874,Z633,Z633⟩,⟨(R u96 Z1452 96),Z5499,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2181 74),(R (R Z6715 u11 11) u75 75),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3044,(R (R Z7356 u11 11) u75 75),Z3044,Z3044⟩⟩,⟨⟨(R Z932 u81 81),Z4604,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1599 96),Z5779,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2347 u101 101),Z6833,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3250,Z7492,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z178,Z3514,Z7758,Z178⟩,⟨(R u85 Z1177 85),Z5127,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1844,(R (R Z6106 u11 11) u75 75),Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z6994,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3758,Z353,Z353⟩,⟨(R u74 Z1339 74),Z5308,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2044 48),Z6380,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2928 113),Z7138,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z697 u10 10),Z3993,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u85 Z1497 85),Z5597,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2236,Z6738,Z2236,Z2236⟩,⟨Z3087,(R (R Z7395 u11 11) u75 75),Z3087,Z3087⟩⟩,⟨⟨(R Z986 u81 81),Z4713,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u32 Z1636 32),Z5816,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),Z6866,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3317,Z7529,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7586,(R u65 Z23 65)⟩,⟨Z1022,Z4875,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5869,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),(R (R Z6918 u11 11) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z247,Z3594,Z247,Z247⟩,⟨(R u32 Z1215 32),Z5178,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1873 37),(R (R Z6240 u11 11) u75 75),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2666,(R (R Z7061 u11 11) u75 75),Z2666,Z2666⟩⟩,⟨⟨(R u74 Z497 74),Z3816,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1388,Z5376,Z1388,Z1388⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6524,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R (R Z7304 u11 11) u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z773 u75 75),Z4233,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1522 32),Z5697,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z6782,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3150,Z7434,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,Z7631,(R u65 Z68 65)⟩,⟨Z1041,Z5047,Z1041,Z1041⟩,⟨Z1757,Z5971,Z1757,Z1757⟩,⟨(R u112 Z2475 112),Z6940,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z293,Z3645,Z293,Z293⟩,⟨Z1255,Z5242,Z1255,Z1255⟩,⟨Z1963,(R (R Z6272 u11 11) u75 75),Z1963,Z1963⟩,⟨(R u54 Z2750 54),Z7085,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R u74 Z605 74),Z3858,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1424 32),Z5414,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2162 u10 10),Z6600,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3006,(R (R Z7329 u11 11) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z894,Z4492,Z894,Z894⟩,⟨(R u96 Z1560 96),Z5743,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,Z6805,Z2327,Z2327⟩,⟨(R Z3205 u118 118),Z7459,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z159,Z3491,Z7732,Z159⟩,⟨(R u85 Z1127 85),Z5070,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1809,Z6048,Z1809,Z1809⟩,⟨(R u113 Z2512 113),Z6964,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z333,Z3697,Z333,Z333⟩,⟨Z1312,Z5272,Z1312,Z1312⟩,⟨Z2010,Z6316,Z2010,Z2010⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7119,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z643 u9 9),Z3879,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1463,Z5505,Z1463,Z1463⟩,⟨Z2191,Z6720,Z2191,Z2191⟩,⟨Z3049,(R (R Z7363 u11 11) u75 75),Z3049,Z3049⟩⟩,⟨⟨Z941,Z4620,Z941,Z941⟩,⟨(R u96 Z1603 96),Z5787,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z6839,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3255 119),Z7499,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z184,Z3538,Z7776,Z184⟩,⟨(R u119 Z1184 119),Z5140,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1848,Z6120,Z1848,Z1848⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7002,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z372,Z3762,Z372,Z372⟩,⟨(R u74 Z1343 74),Z5320,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2050 48),Z6408,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z7144,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z705,Z4029,Z705,Z705⟩,⟨(R u85 Z1501 85),Z5649,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2240 u75 75),Z6745,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3099,Z7400,Z3099,Z3099⟩⟩,⟨⟨Z991,Z4724,Z991,Z991⟩,⟨(R u96 Z1645 96),Z5847,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6873,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3321,Z7536,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3380,Z7591,(R u1 Z36 1)⟩,⟨Z1027,Z4904,Z1027,Z1027⟩,⟨Z1730,Z5883,Z1730,Z1730⟩,⟨(R u112 Z2435 112),(R (R Z6923 u11 11) u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z262,Z3616,Z262,Z262⟩,⟨(R u32 Z1221 32),Z5185,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R Z6244 u11 11) u75 75),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2671,(R (R Z7067 u11 11) u75 75),Z2671,Z2671⟩⟩,⟨⟨(R u74 Z503 74),Z3829,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1401,Z5388,Z1401,Z1401⟩,⟨(R Z2131 u73 73),Z6544,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2988,(R (R Z7309 u11 11) u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4297,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1532 32),Z5705,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6787,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3156 u117 117),Z7441,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,Z7694,(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5058,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1762,Z5992,Z1762,Z1762⟩,⟨(R u112 Z2479 112),Z6946,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3652,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5255,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z6288 u11 11) u75 75),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7092,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z616 u75 75),Z3862,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1431 32),Z5448,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,Z6652,Z2168,Z2168⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7344 u11 11) u75 75),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z907 u50 50),Z4512,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1575 32),Z5748,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z6811,Z2334,Z2334⟩,⟨Z3211,Z7472,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3498,Z7739,(R Z164 u3 3)⟩,⟨(R Z1147 u118 118),Z5083,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1817,Z6065,Z1817,Z1817⟩,⟨(R u113 Z2550 113),Z6982,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3704,Z343,Z343⟩,⟨Z1329,Z5284,Z1329,Z1329⟩,⟨(R u119 Z2022 119),Z6344,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2865 u55 55),Z7126,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3883,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1476,Z5537,Z1476,Z1476⟩,⟨(R Z2212 u11 11),Z6725,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3054,(R (R Z7369 u11 11) u75 75),Z3054,Z3054⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4676,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1607 96),Z5806,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z6846,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7515,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z188,Z3553,Z7785,Z188⟩,⟨(R u85 Z1188 85),Z5144,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1854,Z6142,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7016,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3767,Z380,Z380⟩,⟨(R u74 Z1350 74),Z5357,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2065 112),Z6428,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z7160,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z715 74),Z4113,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1505,Z5669,Z1505,Z1505⟩,⟨(R u48 Z2248 48),(R (R Z6765 u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z7405,Z3105,Z3105⟩⟩,⟨⟨Z996,Z4756,Z996,Z996⟩,⟨(R u96 Z1649 96),Z5854,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z6886,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3325,Z7549,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3388,Z7603,(R u1 Z42 1)⟩,⟨Z1031,Z4916,Z1031,Z1031⟩,⟨(R (R Z1736 u33 33) u50 50),Z5951,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z6930 u11 11) u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨(R u96 Z1236 96),Z5197,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R Z6252 u11 11) u75 75),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2675,Z7072,Z2675,Z2675⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3842,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1409 u75 75),Z5403,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2136,Z6566,Z2136,Z2136⟩,⟨Z2993,(R (R Z7317 u11 11) u75 75),Z2993,Z2993⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4352,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1546 96),Z5720,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,Z6793,Z2302,Z2302⟩,⟨Z3165,Z7446,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,Z7699,(R u65 Z127 65)⟩,⟨(R u54 Z1108 54),Z5062,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6020,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),Z6952,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z309,Z3661,Z309,Z309⟩,⟨(R (R Z1301 u73 73) u81 81),Z5260,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1977,Z6297,Z1977,Z1977⟩,⟨(R u119 Z2822 119),Z7097,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,⟨(R u96 Z1445 96),Z5476,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2172 74),Z6672,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3028,(R (R Z7351 u11 11) u75 75),Z3028,Z3028⟩⟩,⟨⟨Z922,Z4577,Z922,Z922⟩,⟨(R u32 Z1579 32),Z5764,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2343 u101 101),Z6817,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3234,Z7486,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z174,Z3505,Z7752,Z174⟩,⟨(R (R Z1171 u21 21) u55 55),Z5104,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6989,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3716,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1335,Z5303,Z1335,Z1335⟩,⟨(R u48 Z2035 48),Z6360,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u118 118),Z7131,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z671,Z3954,Z671,Z671⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨Z2226,(R (R Z6732 u11 11) u75 75),Z2226,Z2226⟩,⟨Z3077,(R (R Z7382 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨Z979,Z4704,Z979,Z979⟩,⟨(R u32 Z1628 32),Z5812,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z6853,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7522,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z192,Z3560,Z7820,Z192⟩,⟨(R u119 Z1192 119),Z5152,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1859,Z6158,Z1859,Z1859⟩,⟨Z2647,Z7026,Z2647,Z2647⟩⟩,⟨⟨Z386,Z3774,Z386,Z386⟩,⟨Z1360,Z5363,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z6448,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z7171,Z2965,Z2965⟩⟩,⟨⟨Z739,Z4144,Z739,Z739⟩,⟨(R u85 Z1509 85),Z5679,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2255 48),(R (R Z6770 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z7412,Z3121,Z3121⟩⟩,⟨⟨Z1011,Z4773,Z1011,Z1011⟩,⟨(R u96 Z1653 96),Z5859,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),Z6891,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,Z7556,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3341,Z7579,(R u1 Z13 1)⟩,⟨Z1018,Z4848,Z1018,Z1018⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6899,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3575,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1209 32),Z5167,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1868,(R (R Z6234 u11 11) u75 75),Z1868,Z1868⟩,⟨Z2660,(R (R Z7057 u11 11) u75 75),Z2660,Z2660⟩⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,⟨Z1378,Z5372,Z1378,Z1378⟩,⟨(R (R Z2105 u9 9) u33 33),Z6508,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,(R (R Z7298 u11 11) u75 75),Z2978,Z2978⟩⟩,⟨⟨Z765,Z4181,Z765,Z765⟩,⟨Z1519,Z5694,Z1519,Z1519⟩,⟨(R u112 Z2273 112),(R (R Z6778 u11 11) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,Z7420,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,Z7621,(R u65 Z65 65)⟩,⟨Z1038,Z5001,Z1038,Z1038⟩,⟨Z1753,(R (R Z5966 u11 11) u75 75),Z1753,Z1753⟩,⟨(R u112 Z2472 112),Z6936,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z289,Z3641,Z289,Z289⟩,⟨(R u96 Z1245 96),Z5224,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u54 (R u37 Z1932 37) 54),(R (R Z6266 u11 11) u75 75),(R u54 (R u37 Z1932 37) 54),(R u54 (R u37 Z1932 37) 54)⟩,⟨Z2680,Z7080,Z2680,Z2680⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3855,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1414 32),Z5410,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,Z6591,Z2144,Z2144⟩,⟨Z2998,(R (R Z7323 u11 11) u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1557 96),Z5734,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 Z2313 37),Z6800,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3181,Z7454,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z154,Z3467,Z7716,Z154⟩,⟨(R u85 Z1122 85),Z5067,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1798,(R (R Z6040 u11 11) u75 75),Z1798,Z1798⟩,⟨(R u113 Z2506 113),Z6960,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3670,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨(R u37 Z1992 37),Z6308,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u119 Z2833 119),Z7105,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z634,Z3875,Z634,Z634⟩,⟨(R u96 Z1456 96),Z5501,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2182 74),Z6716,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3046,(R (R Z7359 u11 11) u75 75),Z3046,Z3046⟩⟩,⟨⟨(R Z933 u81 81),Z4605,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1600 96),Z5784,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,Z6836,Z2348,Z2348⟩,⟨(R u119 Z3251 119),Z7494,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z179,Z3515,Z7766,Z179⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5133,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1845,(R (R Z6108 u11 11) u75 75),Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6995,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3759,Z354,Z354⟩,⟨Z1340,Z5309,Z1340,Z1340⟩,⟨(R u48 Z2045 48),Z6396,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),Z7139,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z702 74),Z4009,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1498,Z5603,Z1498,Z1498⟩,⟨(R Z2237 u75 75),Z6739,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3088,(R (R Z7396 u11 11) u75 75),Z3088,Z3088⟩⟩,⟨⟨(R Z988 u81 81),Z4716,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u32 Z1642 32),Z5832,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6867,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,Z7530,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,Z7587,(R u65 Z27 65)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨Z1712,Z5870,Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R (R Z6919 u11 11) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z258,Z3613,Z258,Z258⟩,⟨(R u32 Z1216 32),Z5179,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1875 37),(R (R Z6241 u11 11) u75 75),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2667,(R (R Z7062 u11 11) u75 75),Z2667,Z2667⟩⟩,⟨⟨(R u74 Z498 74),Z3817,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1390,Z5377,Z1390,Z1390⟩,⟨Z2110,Z6528,Z2110,Z2110⟩,⟨Z2985,(R (R Z7305 u11 11) u75 75),Z2985,Z2985⟩⟩,⟨⟨Z774,Z4236,Z774,Z774⟩,⟨(R u32 Z1523 32),Z5698,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6783,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3152 u117 117),Z7435,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3434,Z7688,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1070 85),Z5053,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1759,Z5980,Z1759,Z1759⟩,⟨(R u112 Z2476 112),Z6943,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3647,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1275 u9 9),Z5247,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z1968,(R (R Z6282 u11 11) u75 75),Z1968,Z1968⟩,⟨(R u54 Z2754 54),Z7086,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R u74 Z606 74),Z3859,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1425 32),Z5415,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,Z6632,Z2164,Z2164⟩,⟨Z3009,(R (R Z7330 u11 11) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z897,Z4493,Z897,Z897⟩,⟨(R u96 Z1561 96),Z5744,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,Z6807,Z2328,Z2328⟩,⟨(R Z3206 u118 118),Z7460,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z160,Z3493,Z7734,Z160⟩,⟨(R u85 Z1129 85),Z5071,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1812,Z6052,Z1812,Z1812⟩,⟨(R u113 Z2513 113),Z6965,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z334,Z3699,Z334,Z334⟩,⟨Z1314,Z5274,Z1314,Z1314⟩,⟨(R u119 Z2013 119),Z6324,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7121,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z647,Z3880,Z647,Z647⟩,⟨Z1466,Z5506,Z1466,Z1466⟩,⟨Z2200,Z6721,Z2200,Z2200⟩,⟨Z3050,(R (R Z7364 u11 11) u75 75),Z3050,Z3050⟩⟩,⟨⟨(R Z958 u51 51),Z4629,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1604 96),Z5788,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z6841,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3256,Z7500,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z185,Z3539,Z7779,Z185⟩,⟨(R u85 Z1185 85),Z5141,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1850,Z6129,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7003,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z377,Z3763,Z377,Z377⟩,⟨(R u74 Z1347 74),Z5323,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2058 112),Z6412,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),Z7152,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z706,Z4041,Z706,Z706⟩,⟨Z1502,Z5658,Z1502,Z1502⟩,⟨(R Z2241 u75 75),Z6746,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3101,Z7401,Z3101,Z3101⟩⟩,⟨⟨Z992,Z4732,Z992,Z992⟩,⟨(R u96 Z1646 96),Z5849,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6881,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3322,Z7537,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3382,Z7595,(R u1 Z38 1)⟩,⟨Z1028,Z4909,Z1028,Z1028⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z5891 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z6925 u11 11) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z263,Z3617,Z263,Z263⟩,⟨(R u96 Z1229 96),Z5186,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z6249 u11 11) u75 75),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2672,Z7068,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z504 74),Z3830,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1404,Z5389,Z1404,Z1404⟩,⟨(R Z2133 u73 73),Z6548,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2989,(R (R Z7310 u11 11) u75 75),Z2989,Z2989⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4333,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1533 32),Z5706,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z6790,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3157 u117 117),Z7442,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,Z7695,(R u65 Z117 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5059,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1763,Z5996,Z1763,Z1763⟩,⟨(R u112 Z2480 112),Z6948,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3654,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1281,Z5257,Z1281,Z1281⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z6290 u11 11) u75 75),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7093,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,⟨(R u32 Z1432 32),Z5451,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2169 74),Z6664,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7346 u11 11) u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z908 u50 50),Z4533,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1576 32),Z5750,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6812,Z2337,Z2337⟩,⟨Z3223,Z7476,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3500,Z7740,(R Z165 u3 3)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨Z1818,Z6067,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6983,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3706,Z344,Z344⟩,⟨(R Z1330 u10 10),Z5287,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u119 Z2023 119),Z6345,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2872 119),Z7127,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3884,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1478,Z5540,Z1478,Z1478⟩,⟨(R Z2214 u11 11),Z6728,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3055,(R (R Z7377 u11 11) u75 75),Z3055,Z3055⟩⟩,⟨⟨Z967,Z4693,Z967,Z967⟩,⟨(R u96 Z1608 96),Z5807,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z6847,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7516,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z189,Z3555,Z7786,Z189⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5145,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1856,Z6144,Z1856,Z1856⟩,⟨Z2628,Z7019,Z2628,Z2628⟩⟩,⟨⟨Z382,Z3769,Z382,Z382⟩,⟨(R u74 Z1352 74),Z5359,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),Z6440,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z7161,Z2958,Z2958⟩⟩,⟨⟨Z721,Z4124,Z721,Z721⟩,⟨(R u85 Z1506 85),Z5671,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2249 48),(R (R Z6766 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,Z7408,Z3108,Z3108⟩⟩,⟨⟨Z999,Z4757,Z999,Z999⟩,⟨(R u96 Z1650 96),Z5856,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z6887,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,Z7550,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3390,Z7612,(R u1 Z45 1)⟩,⟨Z1034,Z4925,Z1034,Z1034⟩,⟨(R (R Z1737 u33 33) u50 50),Z5953,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z6931 u11 11) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z272,Z3632,Z272,Z272⟩,⟨(R u96 Z1238 96),Z5203,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1924,(R (R Z6254 u11 11) u75 75),Z1924,Z1924⟩,⟨Z2676,Z7073,Z2676,Z2676⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3847,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R Z1410 u75 75),Z5404,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2138,Z6568,Z2138,Z2138⟩,⟨Z2994,(R (R Z7318 u11 11) u75 75),Z2994,Z2994⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4353,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1547 96),Z5723,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,Z6795,Z2305,Z2305⟩,⟨(R u54 Z3166 54),Z7447,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,Z7702,(R u65 Z130 65)⟩,⟨(R u54 Z1111 54),Z5063,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6024,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6953,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z310,Z3663,Z310,Z310⟩,⟨(R Z1302 u81 81),Z5261,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u37 Z1978 37),Z6299,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u119 Z2823 119),Z7098,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z626,Z3869,Z626,Z626⟩,⟨(R u96 Z1446 96),Z5478,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2177 74),Z6704,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3031,(R (R Z7352 u11 11) u75 75),Z3031,Z3031⟩⟩,⟨⟨Z927,Z4581,Z927,Z927⟩,⟨(R u32 Z1580 32),Z5765,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,Z6829,Z2344,Z2344⟩,⟨(R Z3235 u55 55),Z7487,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z175,Z3506,Z7753,Z175⟩,⟨(R (R Z1172 u21 21) u55 55),Z5110,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6990,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3719,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u74 Z1336 74),Z5304,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2038 48),Z6373,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z7134,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z679,Z3973,Z679,Z679⟩,⟨(R Z1487 u21 21),Z5583,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2227,Z6733,Z2227,Z2227⟩,⟨Z3078,(R (R Z7385 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨(R Z983 u81 81),Z4705,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u32 Z1629 32),Z5813,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),Z6854,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7524,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z193,Z3561,Z7830,Z193⟩,⟨(R u119 Z1193 119),Z5157,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1860,Z6162,Z1860,Z1860⟩,⟨Z2648,Z7036,Z2648,Z2648⟩⟩,⟨⟨Z391,Z3793,Z391,Z391⟩,⟨Z1362,Z5368,Z1362,Z1362⟩,⟨(R u112 Z2074 112),Z6497,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7293 u11 11) u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z740,Z4148,Z740,Z740⟩,⟨(R u85 Z1510 85),Z5681,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2259 48),(R (R Z6772 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7413,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z1012,Z4779,Z1012,Z1012⟩,⟨(R u96 Z1654 96),Z5860,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),Z6892,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,Z7564,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3351,Z7582,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1019,Z4854,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5866,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2429 112),Z6900,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u32 Z1210 32),Z5171,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1869,(R (R Z6236 u11 11) u75 75),Z1869,Z1869⟩,⟨Z2664,(R (R Z7058 u11 11) u75 75),Z2664,Z2664⟩⟩,⟨⟨Z404,Z3811,Z404,Z404⟩,⟨(R Z1381 u11 11),Z5373,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6510,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R (R Z7300 u11 11) u75 75),Z2979,Z2979⟩⟩,⟨⟨(R Z771 u75 75),Z4197,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1520 32),Z5695,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6779,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,Z7421,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3399,Z7622,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1039,Z5007,Z1039,Z1039⟩,⟨Z1755,(R (R Z5967 u11 11) u75 75),Z1755,Z1755⟩,⟨(R u112 Z2473 112),Z6937,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z290,Z3642,Z290,Z290⟩,⟨(R u96 Z1247 96),Z5230,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u54 (R u37 Z1934 37) 54),(R (R Z6268 u11 11) u75 75),(R u54 (R u37 Z1934 37) 54),(R u54 (R u37 Z1934 37) 54)⟩,⟨(R u54 Z2748 54),Z7081,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R Z590 u11 11),Z3856,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1419 32),Z5411,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2150,Z6592,Z2150,Z2150⟩,⟨Z2999,(R (R Z7325 u11 11) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4452,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1558 96),Z5738,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6803,Z2314,Z2314⟩,⟨Z3190,Z7455,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z156,Z3488,Z7720,Z156⟩,⟨(R u85 Z1124 85),Z5068,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1799,Z6044,Z1799,Z1799⟩,⟨(R u113 Z2508 113),Z6961,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z331,Z3680,Z331,Z331⟩,⟨Z1309,Z5266,Z1309,Z1309⟩,⟨(R Z2002 u55 55),Z6312,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7106,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z638,Z3877,Z638,Z638⟩,⟨(R u96 Z1457 96),Z5503,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,Z6717,Z2183,Z2183⟩,⟨Z3047,(R (R Z7360 u11 11) u75 75),Z3047,Z3047⟩⟩,⟨⟨(R Z934 u81 81),Z4613,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1601 96),Z5785,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z6837,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u119 Z3252 119),Z7495,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z180,Z3528,Z7767,Z180⟩,⟨Z1180,Z5137,Z1180,Z1180⟩,⟨Z1846,Z6114,Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6999,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3760,Z356,Z356⟩,⟨(R u74 Z1341 74),Z5312,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2047 48),Z6398,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z7142,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z703 74),Z4013,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1499,Z5624,Z1499,Z1499⟩,⟨(R Z2238 u75 75),Z6741,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3092,(R (R Z7397 u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨Z989,Z4720,Z989,Z989⟩,⟨(R u96 Z1643 96),Z5834,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6868,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3319,Z7532,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3375,Z7588,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1024,Z4900,Z1024,Z1024⟩,⟨Z1723,Z5871,Z1723,Z1723⟩,⟨(R u112 Z2433 112),(R (R Z6921 u11 11) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z260,Z3614,Z260,Z260⟩,⟨(R u32 Z1218 32),Z5183,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1880 37),(R (R Z6242 u11 11) u75 75),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2668,(R (R Z7065 u11 11) u75 75),Z2668,Z2668⟩⟩,⟨⟨(R u74 Z501 74),Z3823,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1395,Z5381,Z1395,Z1395⟩,⟨Z2115,Z6532,Z2115,Z2115⟩,⟨Z2986,(R (R Z7306 u11 11) u75 75),Z2986,Z2986⟩⟩,⟨⟨(R Z775 u75 75),Z4293,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1530 32),Z5702,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6784,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3153 u117 117),Z7437,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3436,Z7690,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5056,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1760,Z5989,Z1760,Z1760⟩,⟨(R u112 Z2477 112),Z6944,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3649,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5252,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z6284 u11 11) u75 75),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7088,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u74 Z607 74),Z3860,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1426 32),Z5416,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2166 74),Z6644,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3018,(R (R Z7331 u11 11) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z905 u50 50),Z4496,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1573 32),Z5745,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,Z6808,Z2331,Z2331⟩,⟨(R Z3208 u118 118),Z7468,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z161,Z3495,Z7735,Z161⟩,⟨Z1133,Z5072,Z1133,Z1133⟩,⟨Z1814,Z6062,Z1814,Z1814⟩,⟨(R u113 Z2518 113),Z6969,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z3701,Z335,Z335⟩,⟨Z1316,Z5280,Z1316,Z1316⟩,⟨(R u119 Z2020 119),Z6328,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7122,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z654,Z3881,Z654,Z654⟩,⟨Z1472,Z5508,Z1472,Z1472⟩,⟨Z2201,Z6722,Z2201,Z2201⟩,⟨Z3051,(R (R Z7367 u11 11) u75 75),Z3051,Z3051⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4632,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1605 96),Z5791,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z6842,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,Z7512,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z186,Z3540,Z7780,Z186⟩,⟨(R u85 Z1186 85),Z5142,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1851,Z6131,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z7006,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z378,Z3764,Z378,Z378⟩,⟨Z1348,Z5325,Z1348,Z1348⟩,⟨(R u112 Z2061 112),Z6416,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),Z7155,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z707,Z4044,Z707,Z707⟩,⟨(R u85 Z1503 85),Z5664,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2243 48),Z6747,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,Z7402,Z3103,Z3103⟩⟩,⟨⟨Z993,Z4739,Z993,Z993⟩,⟨(R u96 Z1647 96),Z5852,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,Z6883,Z2401,Z2401⟩,⟨Z3323,Z7538,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3384,Z7596,(R u1 Z39 1)⟩,⟨Z1029,Z4910,Z1029,Z1029⟩,⟨(R Z1734 u33 33),Z5914,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2437 112),(R (R Z6926 u11 11) u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z267,Z3618,Z267,Z267⟩,⟨(R u96 Z1232 96),Z5188,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z6250 u11 11) u75 75),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2673,Z7069,Z2673,Z2673⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3831,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R Z1407 u75 75),Z5393,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R Z2134 u73 73),Z6560,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2990,(R (R Z7311 u11 11) u75 75),Z2990,Z2990⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4337,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1534 32),Z5707,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6791,Z2295,Z2295⟩,⟨Z3158,Z7443,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,Z7696,(R u65 Z118 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5060,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z6949,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨Z1287,Z5258,Z1287,Z1287⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z6292 u11 11) u75 75),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R u119 Z2818 119),Z7094,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z620,Z3864,Z620,Z620⟩,⟨(R u96 Z1440 96),Z5453,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z6668,Z2170,Z2170⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7347 u11 11) u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z920,Z4536,Z920,Z920⟩,⟨(R u32 Z1577 32),Z5751,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,Z6815,Z2340,Z2340⟩,⟨(R Z3232 u55 55),Z7477,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z172,Z3501,Z7748,Z172⟩,⟨(R Z1169 u21 21),Z5097,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6985,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z345,Z3708,Z345,Z345⟩,⟨(R Z1331 u10 10),Z5293,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2025 u101 101),Z6347,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u119 Z2873 119),Z7128,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3885,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1479,Z5541,Z1479,Z1479⟩,⟨Z2217,Z6729,Z2217,Z2217⟩,⟨Z3056,(R (R Z7380 u11 11) u75 75),Z3056,Z3056⟩⟩,⟨⟨Z968,Z4697,Z968,Z968⟩,⟨Z1624,Z5809,Z1624,Z1624⟩,⟨(R u48 Z2363 48),Z6849,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7520,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z190,Z3557,Z7794,Z190⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5146,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1857,Z6146,Z1857,Z1857⟩,⟨Z2645,Z7020,Z2645,Z2645⟩⟩,⟨⟨Z383,Z3771,Z383,Z383⟩,⟨(R u74 Z1353 74),Z5360,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2070 112),Z6444,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,Z7162,Z2959,Z2959⟩⟩,⟨⟨Z724,Z4128,Z724,Z724⟩,⟨(R u85 Z1507 85),Z5674,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2253 48),(R (R Z6768 u11 11) u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,Z7409,Z3109,Z3109⟩⟩,⟨⟨Z1005,Z4763,Z1005,Z1005⟩,⟨(R u96 Z1651 96),Z5857,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z6888,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,Z7551,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3393,Z7615,(R u65 Z62 65)⟩,⟨Z1035,Z4926,Z1035,Z1035⟩,⟨Z1749,Z5956,Z1749,Z1749⟩,⟨(R u48 Z2462 48),Z6932,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z285,Z3633,Z285,Z285⟩,⟨(R u96 Z1241 96),Z5211,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u54 (R u37 Z1927 37) 54),(R (R Z6256 u11 11) u75 75),(R u54 (R u37 Z1927 37) 54),(R u54 (R u37 Z1927 37) 54)⟩,⟨Z2677,Z7075,Z2677,Z2677⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3848,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1411 u75 75),Z5405,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2139,Z6576,Z2139,Z2139⟩,⟨Z2995,(R (R Z7319 u11 11) u75 75),Z2995,Z2995⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4361,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1548 96),Z5724,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2306 37),Z6796,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u54 Z3167 54),Z7450,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3460,Z7703,(R Z139 u75 75)⟩,⟨(R u54 Z1113 54),Z5064,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6026,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6956,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z320,Z3665,Z320,Z320⟩,⟨(R (R Z1304 u73 73) u81 81),Z5262,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u37 Z1981 37),Z6300,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u119 Z2830 119),Z7100,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z627,Z3870,Z627,Z627⟩,⟨(R u96 Z1450 96),Z5479,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2178 74),Z6712,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3032,(R (R Z7353 u11 11) u75 75),Z3032,Z3032⟩⟩,⟨⟨(R Z930 u81 81),Z4589,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1581 32),Z5775,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2345 u101 101),Z6830,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R Z3236 u55 55),Z7488,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z176,Z3510,Z7756,Z176⟩,⟨(R (R Z1174 u21 21) u55 55),Z5116,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1828,Z6100,Z1828,Z1828⟩,⟨(R Z2574 u118 118),Z6991,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z350 u69 69),Z3724,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1337,Z5305,Z1337,Z1337⟩,⟨(R u48 Z2039 48),Z6375,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z7135,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z694 u10 10),Z3981,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1488 u21 21),Z5586,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2229,Z6734,Z2229,Z2229⟩,⟨Z3080,(R (R Z7386 u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R Z984 u81 81),Z4708,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u32 Z1631 32),Z5814,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2377 112),Z6855,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7525,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,Z7842,(R u1 Z195 1)⟩,⟨Z1201,Z5160,Z1201,Z1201⟩,⟨Z1865,Z6164,Z1865,Z1865⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7053 u11 11) u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z392,Z3794,Z392,Z392⟩,⟨Z1369,Z5369,Z1369,Z1369⟩,⟨(R u112 Z2076 112),Z6499,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7294 u11 11) u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z747 u11 11),Z4153,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1511,Z5683,Z1511,Z1511⟩,⟨(R u48 Z2260 48),(R (R Z6773 u11 11) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7414,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z1015,Z4821,Z1015,Z1015⟩,⟨(R u96 Z1655 96),Z5862,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),Z6894,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3335,Z7565,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39166 ok39166)
