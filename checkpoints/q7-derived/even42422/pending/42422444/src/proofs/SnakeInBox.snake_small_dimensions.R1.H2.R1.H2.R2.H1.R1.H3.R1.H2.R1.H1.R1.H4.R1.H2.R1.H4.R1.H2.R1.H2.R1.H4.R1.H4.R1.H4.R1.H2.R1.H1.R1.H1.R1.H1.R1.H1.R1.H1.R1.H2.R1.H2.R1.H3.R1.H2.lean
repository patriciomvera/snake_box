import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s20044 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8043708243428550230044) (lf 286731) (lf 286731)) (node (lf 12416639129) (lf 127552744914956) (lf 12416639129) (lf 12416639129)) (lf 66528037642281) (lf 3277139)) (node (node (lf 1243039680132481045) (lf 9371864822732938641460) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1548449) (lf 135247849275414) (lf 1548449) (lf 1548449)) (lf 68727597867061) (lf 3383707)) (node (node (lf 319523) (lf 1157502079175065608) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 127554489745446) (lf 131405532684431) (lf 131405532684431)) (lf 114852675792889672658419772) (lf 918828887084392492)) (node (node (lf 105015105872015) (lf 17248927854) (lf 105015105872015) (lf 105015105872015)) (lf 50033349713947) (lf 3293461) (lf 8043483056850111528976))) (node (node (node (lf 5033287691) (lf 8043600158137004769310) (lf 5033287691) (lf 5033287691)) (node (lf 4094124061) (lf 90169483231246) (lf 4094124061) (lf 4094124061)) (lf 137454927315146) (lf 3539297)) (node (node (lf 972878685320454280) (lf 8043708259921224646714) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 179225630400578) (lf 909817289648668698) (lf 179225630400578) (lf 179225630400578)) (lf 69827109511255) (lf 711652306357305368)) (node (node (lf 11678318759) (lf 17248141326) (lf 11678318759) (lf 11678318759)) (node (lf 1522263958689046594) (lf 134153707094086) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 115457138711701987074490430) (lf 963869282075574307)) (node (node (lf 7583703057) (lf 1126027460996972648) (lf 7583703057) (lf 7583703057)) (lf 8389369933) (lf 3473693) (lf 9371765728147973521432))) (node (node (node (lf 43431850270731) (lf 9298140884738121613342) (lf 43431850270731) (lf 43431850270731)) (node (lf 16980091037) (lf 1044913185855520782) (lf 16980091037) (lf 16980091037)) (lf 1135039063399170220) (lf 3285391)) (node (node (lf 51129237069845) (lf 9372026965513663807564) (lf 51129237069845) (lf 51129237069845)) (node (lf 12175256455500821782594) (lf 1044943972181000218) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2039929) (lf 1143997876692082712)) (node (node (lf 128105521160359) (lf 1318934) (lf 128105521160359) (lf 128105521160359)) (node (lf 65426781003799) (lf 129757942218856) (lf 65426781003799) (lf 65426781003799)) (lf 2105593) (lf 1080976068271767587)) (node (node (lf 1482805) (lf 1071931485487054856) (lf 1482805) (lf 1482805)) (lf 8523604055) (lf 3506473) (lf 8043492070646436053020))) (node (node (node (lf 44533509398537) (lf 9371864818334892130348) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819226783) (lf 13556596756) (lf 12819226783) (lf 12819226783)) (lf 16040714415) (lf 3424633)) (node (node (lf 52231030431767) (lf 9372081014206750490710) (lf 52231030431767) (lf 52231030431767)) (node (lf 14832738507) (lf 11006525476) (lf 14832738507) (lf 14832738507)) (lf 69827377979451) (lf 1080950779504255006)) (node (node (lf 97318390243469) (lf 11007172644) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901657) (lf 1062960569982271562) (lf 8120901657) (lf 8120901657)) (lf 3514795) (lf 1144031961552699427)) (node (node (lf 16577405111) (lf 909801897023062024) (lf 16577405111) (lf 16577405111)) (lf 106390194915959185433296928) (lf 3547567) (lf 6862999529118679597084)))) (node (node (node (node (lf 22541666230281) (lf 9150566931048665137180) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622837) (lf 135249326424076) (lf 16711622837) (lf 16711622837)) (lf 197920146923560) (lf 3539285)) (node (node (lf 47832447000599) (lf 8043618185729653817398) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105529) (lf 13288128534) (lf 2105529) (lf 2105529)) (lf 1675407238955171892) (lf 3506559)) (node (node (lf 1315079681447600162) (lf 1157554855733985288) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 8781650092566125265038) (lf 137450094542886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139105067245757) (lf 1116987273641484332)) (node (node (lf 1071953480082833550) (lf 1157536168196784198) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1126021967399051466) (lf 3227927) (lf 9371765723749927010320))) (node (node (node (lf 42333143965709) (lf 8043618172535514284062) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009373) (lf 108861181181966) (lf 4094009373) (lf 4094009373)) (lf 62129722466349) (lf 3260771)) (node (node (lf 32437539397643) (lf 9298122885732774887482) (lf 32437539397643) (lf 32437539397643)) (node (lf 14362984647) (lf 11140382746) (lf 14362984647) (lf 14362984647)) (lf 1684415537923153974) (lf 819738699561877528)) (node (node (lf 22542605918217) (lf 17247158292) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158293) (lf 127556905664586) (lf 64327135158293) (lf 64327135158293)) (lf 9445881521099734106334) (lf 954863182198259747)) (node (node (lf 16174686383) (lf 1126030759531855982) (lf 16174686383) (lf 16174686383)) (lf 14832853197) (lf 3490079) (lf 9372026936926361485336))) (node (node (node (lf 43433863536651) (lf 9372080983420424912926) (lf 43433863536651) (lf 43433863536651)) (node (lf 8523341883) (lf 1125977980356149262) (lf 8523341883) (lf 8523341883)) (lf 62129856700463) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 8043744299713359953998) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410416455883) (lf 1126008766681628698) (lf 120410416455883) (lf 120410416455883)) (lf 113643749955258445950943288) (lf 954848888546943004)) (node (node (lf 101716168319113) (lf 141302814277654) (lf 101716168319113) (lf 101716168319113)) (node (lf 135804250415303) (lf 135255768875116) (lf 135804250415303) (lf 135804250415303)) (lf 3219847) (lf 1135019264605519939)) (node (node (lf 12416622757) (lf 90169080578056) (lf 12416622757) (lf 12416622757)) (lf 14967070935) (lf 3506479) (lf 9371657643955939688476))) (node (node (node (lf 82209907429036952849055752) (lf 9372026947921477763116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1056831) (lf 15972810772) (lf 1056831) (lf 1056831)) (lf 62129856913457) (lf 3539321)) (node (node (lf 999903581619609742) (lf 9298276037806919712880) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 15906480269) (lf 134151425392676) (lf 15906480269) (lf 15906480269)) (lf 17114833147) (lf 774711499381112872)) (node (node (lf 130303739076749) (lf 11141390374) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384921) (lf 1126010965704982602) (lf 14564384921) (lf 14564384921)) (lf 3293449) (lf 1135026961187029059)) (node (node (lf 16577388711) (lf 1107960283043348488) (lf 16577388711) (lf 16577388711)) (lf 1826977) (lf 3293511) (lf 9371765730346996776988)))) (node (node (node (node (lf 10268844169) (lf 9372062967922403770396) (lf 10268844169) (lf 10268844169)) (node (lf 1531963) (lf 1062926485121810444) (lf 1531963) (lf 1531963)) (lf 16712016041) (lf 3490139)) (node (node (lf 1252047979033116695) (lf 9371873831031705026614) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9445588753034933305504) (lf 15838576662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104664330421) (lf 963849490866397200)) (node (node (lf 12080971941) (lf 738678858970333196) (lf 12080971941) (lf 12080971941)) (node (lf 5436448785) (lf 1062940778772971558) (lf 5436448785) (lf 5436448785)) (lf 9445872513899808129212) (lf 918829986596020270)) (node (node (lf 1450033) (lf 111061479604298) (lf 1450033) (lf 1450033)) (lf 137453719216330) (lf 3424537) (lf 5829873772398985314328))) (node (node (node (lf 112711552868493) (lf 9371783745845017919518) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107373) (lf 129751902421006) (lf 12685107373) (lf 12685107373)) (lf 1639378441399271468) (lf 3211625)) (node (node (lf 50029859659787) (lf 9298140900131284402234) (lf 50029859659787) (lf 50029859659787)) (node (lf 1630345) (lf 15570108442) (lf 1630345) (lf 1630345)) (lf 140204444672183) (lf 981868287690563608)) (node (node (lf 89464347826477860678565896) (lf 141300532297748) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16443449557) (lf 135253487173706) (lf 16443449557) (lf 16443449557)) (lf 9445881518900173848766) (lf 1116992771199623222)) (node (node (lf 11879653521) (lf 639585919380340744) (lf 11879653521) (lf 11879653521)) (lf 14832803997) (lf 3326245) (lf 6420178592157042720796))) (node (node (node (lf 113811198713999) (lf 9371783751342576058408) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341855) (lf 108856348983316) (lf 8523341855) (lf 8523341855)) (lf 1648379043718479918) (lf 3277173)) (node (node (lf 990895282853224588) (lf 9150666037728258162766) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1679437) (lf 1099005860212703258) (lf 1679437) (lf 1679437)) (lf 136905775554793) (lf 1134992876326117404)) (node (node (lf 8560081976655523119240) (lf 134151224066070) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 135254830153943) (lf 135256305746036) (lf 135254830153943) (lf 135254830153943)) (lf 3285391) (lf 1144027563506122787)) (node (node (lf 16443154597) (lf 111059801817096) (lf 16443154597) (lf 16443154597)) (lf 17114587343) (lf 3424567) (lf 6862963500321660567580))) (node (node (node (lf 7674566190327676371080) (lf 9297996778346138517550) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 96718788214909369626001440) (lf 111056177938452) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 111225898279994892218925104) (lf 3375485)) (node (node (lf 270365) (lf 88520082333708) (lf 270365) (lf 270365)) (node (lf 43435743043599) (lf 909817290185850916) (lf 43435743043599) (lf 43435743043599)) (lf 2072701) (lf 1080956277062172707)) (node (node (lf 1062952877965025420) (lf 17248632906) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 2040025) (lf 1071986461069115474) (lf 2040025) (lf 2040025)) (lf 3244303) (lf 1144046255204073539)) (node (node (lf 3825655833) (lf 9395453964) (lf 3825655833) (lf 3825655833)) (lf 1810593) (lf 3293515) (lf 7896044218846057807900)))) (node (node (node (node (lf 1006739467) (lf 8043555122140730982430) (lf 1006739467) (lf 1006739467)) (node (lf 16845889723) (lf 9529622542) (lf 16845889723) (lf 16845889723)) (lf 1941707) (lf 3440993)) (node (node (lf 84628054252200188107210760) (lf 9372080996614564446262) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1745101) (lf 16778215446) (lf 1745101) (lf 1745101)) (lf 136355885252788) (lf 1116971880478695440)) (node (node (lf 1324087979945549858) (lf 1157559254048997388) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1712333) (lf 13288226886) (lf 1712333) (lf 1712333)) (lf 69826975227999) (lf 1116988373153112110)) (node (node (lf 3288702993) (lf 141302814277714) (lf 3288702993) (lf 3288702993)) (lf 6241869901) (lf 3244315) (lf 6862900447727854010392))) (node (node (node (lf 112161729937549) (lf 8043735266125826129950) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685058205) (lf 137448483930126) (lf 12685058205) (lf 12685058205)) (lf 139104396091597) (lf 3244397)) (node (node (lf 10404369013426501148682) (lf 9372062984415078187066) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1908873) (lf 16509747226) (lf 1908873) (lf 1908873)) (lf 139654621749430) (lf 1116976278525206552)) (node (node (lf 128104447402149) (lf 141303082745876) (lf 128104447402149) (lf 128104447402149)) (node (lf 48934106587159) (lf 15972810834) (lf 48934106587159) (lf 48934106587159)) (lf 1056889) (lf 981886979388497978)) (node (node (lf 1499317) (lf 9126985736) (lf 1499317) (lf 1499317)) (lf 6376087639) (lf 3309863) (lf 7526983236581629083676))) (node (node (node (lf 927837191354318991) (lf 9371927866530652176424) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325179) (lf 137447140966420) (lf 17114325179) (lf 17114325179)) (lf 140203907735727) (lf 3277175)) (node (node (lf 34636696870927) (lf 9372081013107238862932) (lf 34636696870927) (lf 34636696870927)) (node (lf 12249124504285802504266) (lf 1126035154961088538) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 9445854497302006923448) (lf 819741997224189982)) (node (node (lf 1417261) (lf 2105370) (lf 1417261) (lf 1417261)) (node (lf 5973401685) (lf 9224281872839343685702) (lf 5973401685) (lf 5973401685)) (lf 3350935) (lf 1144030862041055267)) (node (node (lf 65424633159703) (lf 130851011411976) (lf 65424633159703) (lf 65424633159703)) (lf 778321) (lf 3440961) (lf 9371720694350722990108))) (node (node (node (lf 29139004497941) (lf 9298239972726016966702) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564833) (lf 108856348983318) (lf 1564833) (lf 1564833)) (lf 9445818464106941382832) (lf 3473789)) (node (node (lf 1319069) (lf 141302814277665) (lf 1319069) (lf 1319069)) (node (lf 61029271330831) (lf 1125990074984054820) (lf 61029271330831) (lf 61029271330831)) (lf 68727732019261) (lf 1144006672784883747)) (node (node (lf 61026049777679) (lf 17248878696) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232909905947) (lf 1108016358136594514) (lf 52232909905947) (lf 52232909905947)) (lf 3490065) (lf 1144050653250650179)) (node (node (lf 8120639529) (lf 747674509460684812) (lf 8120639529) (lf 8120639529)) (lf 1712289) (lf 3490125) (lf 9297996768450533867548))))) (node (node (node (node (node (lf 548875) (lf 8043735265026314502172) (lf 548875) (lf 548875)) (node (lf 16711622839) (lf 129751768203276) (lf 16711622839) (lf 16711622839)) (lf 197920146980969) (lf 3293523)) (node (node (lf 1243039680132513813) (lf 8855364995867386429492) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 2105533) (lf 137447140966422) (lf 2105533) (lf 2105533)) (lf 66528305913909) (lf 3408255)) (node (node (lf 1351717) (lf 141296371138568) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 129753513033766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 114852675792889672658288700) (lf 927836086473351212)) (node (node (lf 131404458746023) (lf 17248977012) (lf 131404458746023) (lf 131404458746023)) (lf 67626072694811) (lf 3326229) (lf 9371648630159615164432))) (node (node (node (lf 5033385995) (lf 9371765731446508404766) (lf 5033385995) (lf 5033385995)) (node (lf 8389107771) (lf 738668409717555214) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 3162467)) (node (node (lf 972878685320454280) (lf 8855364999165921312826) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 179226167271490) (lf 90165456699418) (lf 179226167271490) (lf 179226167271490)) (lf 69827109511223) (lf 783709902542848024)) (node (node (lf 12215189671) (lf 1157552657113350158) (lf 12215189671) (lf 12215189671)) (node (lf 1522266157712302146) (lf 135253218738246) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 140204578889967) (lf 981883680853491747)) (node (node (lf 11879702701) (lf 1157559260491448428) (lf 11879702701) (lf 11879702701)) (lf 6241755165) (lf 3490077) (lf 8043618169236979400728))) (node (node (node (lf 25840603766799) (lf 9371927861033094037534) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341815) (lf 1062927584633438222) (lf 4228341815) (lf 4228341815)) (lf 1957999) (lf 3408241)) (node (node (lf 33537051025421) (lf 9372062994310682837068) (lf 33537051025421) (lf 33537051025421)) (node (lf 12175202411205714526218) (lf 1071965570347876378) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 66528440393833) (lf 711654507528044572)) (node (node (lf 128104447402121) (lf 2105366) (lf 128104447402121) (lf 128104447402121)) (node (lf 65427317907479) (lf 130857453863016) (lf 65427317907479) (lf 65427317907479)) (lf 2105585) (lf 1080976068271767619)) (node (node (lf 64325524299797) (lf 1098953083653931016) (lf 64325524299797) (lf 64325524299797)) (lf 6376054815) (lf 3522857) (lf 8855148809891132719132))) (node (node (node (lf 82208726765350394861289480) (lf 8855364991469339918380) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 17114325167) (lf 671764) (lf 17114325167) (lf 17114325167)) (lf 140203773255855) (lf 3449251)) (node (node (lf 86441664369572614550798350) (lf 9298239996915272777818) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13758980237) (lf 127554355527716) (lf 13758980237) (lf 13758980237)) (lf 68727731871803) (lf 1116979577059827742)) (node (node (lf 130304007577765) (lf 11006910500) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564384981) (lf 1071967769371230282) (lf 14564384981) (lf 14564384981)) (lf 3547567) (lf 1144031961552699459)) (node (node (lf 135802102669479) (lf 1044909887320637448) (lf 135802102669479) (lf 135802102669479)) (lf 1827037) (lf 3162439) (lf 8043591149838238384156)))) (node (node (node (node (lf 145137145610249) (lf 9298140883638609985564) (lf 145137145610249) (lf 145137145610249)) (node (lf 12416524441) (lf 137448349712396) (lf 12416524441) (lf 12416524441)) (lf 16712081641) (lf 3359063)) (node (node (lf 47832447049751) (lf 9371864823832450269238) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450145) (lf 13556596758) (lf 1450145) (lf 1450145)) (lf 139104933028053) (lf 3539327)) (node (node (lf 99517413531813) (lf 1157559253780561928) (lf 99517413531813) (lf 99517413531813)) (node (lf 7583965263) (lf 891803991187963942) (lf 7583965263) (lf 7583965263)) (lf 9445872513900345131228) (lf 1135001672419213347)) (node (node (lf 1071961176731410574) (lf 1157552660871446598) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 122060556427466) (lf 3277079) (lf 8043618164838932889616))) (node (node (node (lf 42334217707533) (lf 8855274911780210950174) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107757) (lf 111060204470286) (lf 8389107757) (lf 8389107757)) (lf 68726792233005) (lf 3309923)) (node (node (lf 50029725442059) (lf 9371909862027747311674) (lf 50029725442059) (lf 50029725442059)) (node (lf 1712327) (lf 13288128538) (lf 1712327) (lf 1712327)) (lf 1684412239320891446) (lf 954846689523687448)) (node (node (lf 57727112241189) (lf 1318932) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544200349672429731860) (lf 129755928952906) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9445881521099734106302) (lf 963870381587218467)) (node (node (lf 11879686313) (lf 1126034058066739316) (lf 11879686313) (lf 11879686313)) (lf 14832853149) (lf 3178789) (lf 9372080980121890029592))) (node (node (node (lf 9961593105863934074890) (lf 9371765736944066543656) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228309023) (lf 1745010708) (lf 4228309023) (lf 4228309023)) (lf 69826438094895) (lf 3506545)) (node (node (lf 103364831715468) (lf 9150548944137946316878) (lf 103364831715468) (lf 103364831715468)) (node (lf 14698520779) (lf 1062960569982205978) (lf 14698520779) (lf 14698520779)) (lf 113643749955258445950812216) (lf 963856087935901724)) (node (node (lf 128105521160357) (lf 129753177489430) (lf 128105521160357) (lf 128105521160357)) (node (lf 135804653068487) (lf 137454792163436) (lf 135804653068487) (lf 135804653068487)) (lf 3227907) (lf 1144026463994478659)) (node (node (lf 16443187381) (lf 738665111182671880) (lf 16443187381) (lf 16443187381)) (lf 14967038159) (lf 3391797) (lf 6862945485923151052828))) (node (node (node (lf 79724190736521) (lf 9372080991117006307372) (lf 79724190736521) (lf 79724190736521)) (node (lf 499761) (lf 16375513108) (lf 499761) (lf 499761)) (lf 62129722695761) (lf 3187075)) (node (node (lf 999903581619609742) (lf 9372063014101892137072) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8707854109071898132620) (lf 135250937036836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980598971) (lf 783718698635870248)) (node (node (lf 846773498580074636) (lf 17248337958) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1777877) (lf 1071984262045827154) (lf 1777877) (lf 1777877)) (lf 3326217) (lf 1117024657037197379)) (node (node (lf 135802505322663) (lf 1125974681821265928) (lf 135802505322663) (lf 135802505322663)) (lf 1810649) (lf 3342663) (lf 7527109337371195686940)))) (node (node (node (node (lf 11342585993) (lf 9372080982320913285148) (lf 11342585993) (lf 11342585993)) (node (lf 67624059232283) (lf 1071933684510769164) (lf 67624059232283) (lf 67624059232283)) (lf 136355549880488) (lf 3318163)) (node (node (lf 1253401) (lf 9371900852629469298742) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 15972810774) (lf 581699) (lf 581699)) (lf 138555110105300) (lf 1080943082922598416)) (node (node (lf 12081004709) (lf 1157515273583230988) (lf 12081004709) (lf 12081004709)) (node (lf 7583965201) (lf 1071947978161930278) (lf 7583965201) (lf 7583965201)) (lf 9445872510601273245884) (lf 963865983540813870)) (node (node (lf 3288719401) (lf 111059332120650) (lf 3288719401) (lf 3288719401)) (lf 137453853434058) (lf 3473689) (lf 6198808653873847435288))) (node (node (node (lf 112711552966797) (lf 8043699237328807100446) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107357) (lf 130851414065166) (lf 12685107357) (lf 12685107357)) (lf 16175177901) (lf 3309929)) (node (node (lf 50031738740763) (lf 9371927876426256826426) (lf 50031738740763) (lf 50031738740763)) (node (lf 1908945) (lf 15838576666) (lf 1908945) (lf 1908945)) (lf 136905775308983) (lf 1080947480969109528)) (node (node (lf 97318121824421) (lf 111061479538708) (lf 97318121824421) (lf 97318121824421)) (node (lf 16443482325) (lf 137452510462026) (lf 16443482325) (lf 16443482325)) (lf 2105473) (lf 1144014369366392867)) (node (node (lf 16174686377) (lf 74768535683080) (lf 16174686377) (lf 16174686377)) (lf 16980353229) (lf 3211559) (lf 6641539521041959993372))) (node (node (node (lf 95668115996815) (lf 9371864816135868874792) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819325111) (lf 127550328356884) (lf 12819325111) (lf 12819325111)) (lf 1648386740299874350) (lf 3309941)) (node (node (lf 17044242358287) (lf 9298239990318203011150) (lf 17044242358287) (lf 17044242358287)) (node (lf 59928820162635) (lf 1108013059601661978) (lf 59928820162635) (lf 59928820162635)) (lf 9445854497302812360920) (lf 1134992876326379548)) (node (node (lf 8560118005452542083208) (lf 141303753916438) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 135254427492550) (lf 137455329034356) (lf 135254427492550) (lf 135254427492550)) (lf 3293443) (lf 963886874261880867)) (node (node (lf 134702591025317) (lf 9127477256) (lf 134702591025317) (lf 134702591025317)) (lf 14966972575) (lf 3350935) (lf 8043555121041219354652))) (node (node (node (lf 7674638256168252850316) (lf 9371783754641110941742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564861) (lf 129749620506644) (lf 1564861) (lf 1564861)) (lf 9445818464107210014928) (lf 3391869)) (node (node (lf 270361) (lf 88520216551438) (lf 270361) (lf 270361)) (node (lf 52232104534031) (lf 9224281854147646013476) (lf 52232104534031) (lf 52232104534031)) (lf 68727732084845) (lf 1080956277062393896)) (node (node (lf 1062952877763625100) (lf 1318994) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1777817) (lf 1108015258624950354) (lf 1777817) (lf 1777817)) (lf 3408145) (lf 1135043453861691427)) (node (node (lf 3825639449) (lf 90169349013516) (lf 3825639449) (lf 3825639449)) (lf 2105561) (lf 3342667) (lf 8043618171436002656284)))) (node (node (node (node (lf 1812045835) (lf 8043564129339985739806) (lf 1812045835) (lf 1812045835)) (node (lf 137451705696443) (lf 9529638926) (lf 137451705696443) (lf 137451705696443)) (lf 2056431) (lf 3473761)) (node (node (lf 84628054252200188107194376) (lf 8043699252721969889338) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1736908) (lf 111056177938454) (lf 1736908) (lf 1736908)) (lf 138554908508340) (lf 1134986279256612880)) (node (node (lf 1324087980348203042) (lf 88520215658510) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 16174948557) (lf 127556637229126) (lf 16174948557) (lf 16174948557)) (lf 115457138711704186634747966) (lf 1135002771931029550)) (node (node (lf 7583703085) (lf 141303753916498) (lf 7583703085) (lf 7583703085)) (lf 8389369947) (lf 3277083) (lf 8043492068447412797464))) (node (node (node (lf 112161730035853) (lf 8043744273325080887326) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980091061) (lf 909805195557945358) (lf 16980091061) (lf 16980091061)) (lf 139104396091565) (lf 3309933)) (node (node (lf 1286173) (lf 8855365009061525962828) (lf 1286173) (lf 1286173)) (node (lf 1044953874766020744) (lf 16778215450) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 136356019486902) (lf 1134990677302861848)) (node (node (lf 97318121824393) (lf 141303216979988) (lf 97318121824393) (lf 97318121824393)) (node (lf 52232641470487) (lf 16375513170) (lf 52232641470487) (lf 52232641470487)) (lf 1056881) (lf 1080966172667043898)) (node (node (lf 1532085) (lf 9127018504) (lf 1532085) (lf 1532085)) (lf 6376087631) (lf 3326247) (lf 7600770212876601507868))) (node (node (node (lf 113261375897743) (lf 9372080988917983051816) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819292335) (lf 11006148628) (lf 12819292335) (lf 12819292335)) (lf 132507191861423) (lf 3309943)) (node (node (lf 52228882915343) (lf 9298140915524447191126) (lf 52228882915343) (lf 52228882915343)) (node (lf 100344827939109294114947084) (lf 91270471270436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445854496202495295672) (lf 837756396606275614)) (node (node (lf 59926403915789) (lf 141303082745882) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401625) (lf 1062958370959016006) (lf 5973401625) (lf 5973401625)) (lf 3416479) (lf 1080981565829988387)) (node (node (lf 11437512784544570728486) (lf 134149546344456) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 761945) (lf 3473729) (lf 6715398554930970476572))) (node (node (node (lf 46731190542357) (lf 9372080992216517935150) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105535) (lf 127550328356886) (lf 2105535) (lf 2105535)) (lf 9445818463007429755056) (lf 3506557)) (node (node (lf 1319065) (lf 141303082745889) (lf 1319065) (lf 1319065)) (node (lf 122609439695047) (lf 108862791794726) (lf 122609439695047) (lf 122609439695047)) (lf 68727329366109) (lf 1144006672785104936)) (node (node (lf 91277957943850287122137102) (lf 15839010924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 52232909840411) (lf 3522833) (lf 1144052852273938499)) (node (node (lf 8120639513) (lf 108861046964236) (lf 8120639513) (lf 8120639513)) (lf 9445732885817342951584) (lf 3162451) (lf 9371783744745506291740))))) (node (node (node (node (node (lf 141841429446666) (lf 8043744272225569259548) (lf 141841429446666) (lf 141841429446666)) (node (lf 12416622761) (lf 130851279847436) (lf 12416622761) (lf 12416622761)) (lf 1621361844068098088) (lf 3342675)) (node (node (lf 30238650343447) (lf 9372026952319524274228) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515697) (lf 11006148630) (lf 1515697) (lf 1515697)) (lf 68727329169461) (lf 3441023)) (node (node (lf 1315075283132653602) (lf 10805641224) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 8191291231262545068174) (lf 134151559610406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 114852675792889672121417788) (lf 1080958476085461027)) (node (node (lf 131403384938639) (lf 17248993398) (lf 131403384938639) (lf 131403384938639)) (lf 67626072629275) (lf 3162391) (lf 6862900443329807499280))) (node (node (node (lf 1155085) (lf 7600896314765679738910) (lf 1155085) (lf 1155085)) (node (lf 4094074909) (lf 91268994875406) (lf 4094074909) (lf 4094074909)) (lf 68727060930637) (lf 3195235)) (node (node (lf 32437673631771) (lf 8043735281518988918842) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762757849154) (lf 1107975676205760538) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 66528440148023) (lf 810731499300347928)) (node (node (lf 12215238823) (lf 1157555955648282638) (lf 12215238823) (lf 12215238823)) (node (lf 1522266157846519874) (lf 137452242026566) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 140204578889951) (lf 1116991671687872547)) (node (node (lf 11879702697) (lf 1126029660020228204) (lf 11879702697) (lf 11879702697)) (lf 8389369885) (lf 3359007) (lf 9371864807339775852568))) (node (node (node (lf 43432789811215) (lf 9150666011339979096094) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341807) (lf 1071934784022396942) (lf 4228341807) (lf 4228341807)) (lf 69826572574799) (lf 3441009)) (node (node (lf 51129237069837) (lf 9372081008709192351820) (lf 51129237069837) (lf 51129237069837)) (node (lf 12175256454401242972170) (lf 1098987168514752538) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 66528306077785) (lf 810733698323603484)) (node (node (lf 97318121808009) (lf 17247649814) (lf 97318121808009) (lf 97318121808009)) (node (lf 65426780905495) (lf 134155988795496) (lf 65426780905495) (lf 65426780905495)) (lf 3187075) (lf 1117004865827602499)) (node (node (lf 64324987297813) (lf 1107960283042889736) (lf 64324987297813) (lf 64324987297813)) (lf 6375989279) (lf 3391789) (lf 9150296715071022415900))) (node (node (node (lf 82209907429036952849072140) (lf 9298140892434703007788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516153) (lf 15570108436) (lf 516153) (lf 516153)) (lf 1144046262788145326) (lf 3473785)) (node (node (lf 86441664369572614550765582) (lf 9298276025712291807322) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15906611405) (lf 129753378816036) (lf 15906611405) (lf 15906611405)) (lf 69827243499579) (lf 1144001175226703902)) (node (node (lf 103915460010125) (lf 17248321572) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777879) (lf 1098989367538106442) (lf 1777879) (lf 1777879)) (lf 3178761) (lf 1080983764853276739)) (node (node (lf 12819292327) (lf 1062924286098554888) (lf 12819292327) (lf 12819292327)) (lf 1827033) (lf 3211591) (lf 6863008536317934354460)))) (node (node (node (node (lf 145138219352073) (lf 9371927859933582409756) (lf 145138219352073) (lf 145138219352073)) (node (lf 16711622825) (lf 891789697536802828) (lf 16711622825) (lf 16711622825)) (lf 136905372803241) (lf 3424599)) (node (node (lf 1252047977422454807) (lf 7896134305132256542774) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 2105521) (lf 671766) (lf 2105521) (lf 2105521)) (lf 139104933028021) (lf 756683906732064784)) (node (node (lf 98967590600869) (lf 1125988426656464904) (lf 98967590600869) (lf 98967590600869)) (node (lf 5436465169) (lf 909818389697478694) (lf 5436465169) (lf 5436465169)) (lf 9445872513900345131196) (lf 1135001672419401772)) (node (node (lf 8781505959783715618958) (lf 1062958374515998790) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 137453853442267) (lf 3293463) (lf 9371864802941729341456))) (node (node (node (lf 9887797121270329483274) (lf 9150422816960100646942) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8389107741) (lf 9530130446) (lf 8389107741) (lf 8389107741)) (lf 1639378441600868428) (lf 3342691)) (node (node (lf 50031738724379) (lf 8855419042361449857082) (lf 50031738724379) (lf 50031738724379)) (node (lf 1777863) (lf 13556596762) (lf 1777863) (lf 1777863)) (lf 1684415537855774774) (lf 954846689523949592)) (node (node (lf 57727112241161) (lf 2105364) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726248130400632852) (lf 130855440597066) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445881521099733975230) (lf 981884780365135907)) (node (node (lf 11879686289) (lf 1126035157578367094) (lf 11879686289) (lf 11879686289)) (lf 14832804045) (lf 3260709) (lf 6198817663272125448220))) (node (node (node (lf 9961593105864873598986) (lf 8043618178033072422952) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4228243487) (lf 180244) (lf 4228243487) (lf 4228243487)) (lf 1648386740367253582) (lf 3539313)) (node (node (lf 120958896832669) (lf 9298122896727891165262) (lf 120958896832669) (lf 120958896832669)) (node (lf 14698537163) (lf 129749620506650) (lf 14698537163) (lf 14698537163)) (lf 113643749955258445145505848) (lf 981870486714081308)) (node (node (lf 128104447385737) (lf 141303082745878) (lf 128104447385737) (lf 128104447385737)) (node (lf 1108007568621101254) (lf 134156391448686) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3252619) (lf 1080977167783411747)) (node (node (lf 12685058213) (lf 91268592222216) (lf 12685058213) (lf 12685058213)) (lf 17114587351) (lf 3424565) (lf 8043537106642709839900))) (node (node (node (lf 97316511015053) (lf 7600896323561772761134) (lf 97316511015053) (lf 97316511015053)) (node (lf 466993) (lf 16509747220) (lf 466993) (lf 466993)) (lf 111225898279995991998988336) (lf 3219847)) (node (node (lf 1318945) (lf 9372081028500401651824) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 137449960325156) (lf 1695823) (lf 1695823)) (lf 17114816699) (lf 918826688061136936)) (node (node (lf 1062952877965025444) (lf 17248600134) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16711885013) (lf 1108013059601662034) (lf 16711885013) (lf 16711885013)) (lf 3244301) (lf 1135039055815114787)) (node (node (lf 1107989974287311014) (lf 78074720927756) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1810641) (lf 3195211) (lf 7600896313666168111132)))) (node (node (node (node (lf 11342651529) (lf 8043537107742221467678) (lf 11342651529) (lf 11342651529)) (node (lf 67624193450011) (lf 1107962482066604044) (lf 67624193450011) (lf 67624193450011)) (lf 1958125) (lf 3375457)) (node (node (lf 13745439023113) (lf 9372026953419035902006) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 16375513110) (lf 614467) (lf 614467)) (lf 138555110105268) (lf 1080943082922860560)) (node (node (lf 1368103) (lf 10805673996) (lf 1368103) (lf 1368103)) (node (lf 1712335) (lf 1125991174495682598) (lf 1712335) (lf 1712335)) (lf 2089087) (lf 981880382318731310)) (node (node (lf 3288719377) (lf 1157560357721391178) (lf 3288719377) (lf 3288719377)) (lf 1810525) (lf 3490073) (lf 6862891440528599253016))) (node (node (node (lf 94568470151309) (lf 9371864810638310735902) (lf 94568470151309) (lf 94568470151309)) (node (lf 16980091067) (lf 134149948997646) (lf 16980091067) (lf 16980091067)) (lf 16980484301) (lf 3342697)) (node (node (lf 50031738707979) (lf 9298239979323086733370) (lf 50031738707979) (lf 50031738707979)) (node (lf 1908953) (lf 15972810778) (lf 1908953) (lf 1908953)) (lf 140204310192311) (lf 1080947480969371672)) (node (node (lf 101716168335525) (lf 17247649812) (lf 101716168335525) (lf 101716168335525)) (node (lf 134155184308437) (lf 15570108498) (lf 134155184308437) (lf 134155184308437)) (lf 1056895) (lf 1144014369366499382)) (node (node (lf 16174686353) (lf 9126969352) (lf 16174686353) (lf 16174686353)) (lf 14832738461) (lf 3227943) (lf 6715326497336932417564))) (node (node (node (lf 113260302041231) (lf 8855364989270316662824) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819325103) (lf 130849265893396) (lf 12819325103) (lf 12819325103)) (lf 17114734831) (lf 3211639)) (node (node (lf 34636696870935) (lf 9372062995410194464846) (lf 34636696870935) (lf 34636696870935)) (node (lf 59929625469003) (lf 1108019656671526938) (lf 59929625469003) (lf 59929625469003)) (lf 9445854497302812360888) (lf 1144000075715338268)) (node (node (lf 8560118009301034123400) (lf 137449758998550) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1108007568621101254) (lf 137455463252086) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3318163) (lf 1117009263874179107)) (node (node (lf 1098981675520925860) (lf 127552476479496) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 778333) (lf 3375425) (lf 8855211860285916020764))) (node (node (node (lf 7674638256168252850312) (lf 9298086850338686091310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564857) (lf 90162369609750) (lf 1564857) (lf 1564857)) (lf 9445818464107210014896) (lf 3416479)) (node (node (lf 270353) (lf 10805583892) (lf 270353) (lf 270353)) (node (lf 61028197556239) (lf 1044925280483426340) (lf 61028197556239) (lf 61028197556239)) (lf 68727732084797) (lf 1116985074618007587)) (node (node (lf 8707709976289488437388) (lf 2105426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711884953) (lf 1126029657402867794) (lf 16711884953) (lf 16711884953)) (lf 3440913) (lf 1135043453861691459)) (node (node (lf 8120639541) (lf 738667310205927436) (lf 8120639541) (lf 8120639541)) (lf 1777825) (lf 3391821) (lf 8855274910680699322396)))) (node (node (node (node (lf 5033271307) (lf 8043591150937750011934) (lf 5033271307) (lf 5033271307)) (node (lf 4094124085) (lf 1107963581577740302) (lf 4094124085) (lf 4094124085)) (lf 1958091) (lf 3490145)) (node (node (lf 118757994471560) (lf 9298077849736501100602) (lf 118757994471560) (lf 118757994471560)) (node (lf 1630279) (lf 11006148634) (lf 1630279) (lf 1630279)) (lf 1135043461982617780) (lf 1143993478645571600)) (node (node (lf 100617059377319) (lf 141296773791758) (lf 100617059377319) (lf 100617059377319)) (node (lf 1974481) (lf 129755660517446) (lf 1974481) (lf 1974481)) (lf 115457138711704186634616894) (lf 1144009971319988270)) (node (node (lf 3288670225) (lf 1157554862176436328) (lf 3288670225) (lf 3288670225)) (lf 8389369941) (lf 3391773) (lf 8043537104443686584344))) (node (node (node (lf 918828892453732493) (lf 8855419026968287068190) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992669) (lf 9076707889463073259534) (lf 12684992669) (lf 12684992669)) (lf 132507057627309) (lf 3211631)) (node (node (lf 15944730714125) (lf 9298140910026889052236) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 909835981346619418) (lf 1663051) (lf 1663051)) (lf 1144050661371592886) (lf 1134990677303123992)) (node (node (lf 128104984289447) (lf 141303619682324) (lf 128104984289447) (lf 128104984289447)) (node (lf 65426781003847) (lf 16509747282) (lf 65426781003847) (lf 65426781003847)) (lf 2105599) (lf 1116994970222805027)) (node (node (lf 1532087) (lf 891787497707880456) (lf 1532087) (lf 1532087)) (lf 8523604059) (lf 3424553) (lf 7822131141761518780444))) (node (node (node (lf 1187857) (lf 9371765739143089799212) (lf 1187857) (lf 1187857)) (node (lf 12819292319) (lf 11140382740) (lf 12819292319) (lf 12819292319)) (lf 17114718415) (lf 3375481)) (node (node (lf 52231030431771) (lf 9371927891819419615318) (lf 52231030431771) (lf 52231030431771)) (node (lf 12249124504285802504204) (lf 108862657576996) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 2056315) (lf 963857187447529502)) (node (node (lf 11068532865974057410572) (lf 141303619682330) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8120901717) (lf 1126008766681727046) (lf 8120901717) (lf 8120901717)) (lf 3449251) (lf 1117010363385823267)) (node (node (lf 11437512784544570728470) (lf 135249057988616) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1056857) (lf 3506497) (lf 6862972507520915324956))) (node (node (node (lf 46732801155093) (lf 9371765743541136310324) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548473) (lf 130849265893398) (lf 1548473) (lf 1548473)) (lf 2007157) (lf 3539325)) (node (node (lf 1319057) (lf 134151224172660) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 111061815083046) (lf 113813078204559) (lf 113813078204559)) (lf 68727329366077) (lf 783720897659125804)) (node (node (lf 97318524477583) (lf 17248911468) (lf 97318524477583) (lf 97318524477583)) (lf 67626341195803) (lf 3178773) (lf 5829873768000938803216)) (node (node (lf 12416639157) (lf 111060070252556) (lf 12416639157) (lf 12416639157)) (lf 23757078562) (lf 3195219) (lf 8043699236229295472668))))) (node (node (node (node (node (lf 1122313) (lf 8855419025868775440412) (lf 1122313) (lf 1122313)) (node (lf 12416622745) (lf 134149814779916) (lf 12416622745) (lf 12416622745)) (lf 197919610052648) (lf 3391829)) (node (node (lf 47830836387863) (lf 9372080995515052818484) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515681) (lf 11140382742) (lf 1515681) (lf 1515681)) (lf 1675405039931916340) (lf 3473791)) (node (node (lf 1315079681179164706) (lf 1157552656710696968) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8781650092566125297806) (lf 135251071254566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 114852675792886373586534460) (lf 1080958476085649452)) (node (node (lf 1071961176731410598) (lf 17249026170) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 104576584825608357357961290) (lf 3211543) (lf 8043492064049366286352))) (node (node (node (lf 24740957921293) (lf 7896044219945569435678) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107765) (lf 747675608972312590) (lf 8389107765) (lf 8389107765)) (lf 68727060930605) (lf 3228003)) (node (node (lf 50029859676187) (lf 8043744288718243676218) (lf 50029859676187) (lf 50029859676187)) (node (lf 14430101703) (lf 1125990074983677978) (lf 14430101703) (lf 14430101703)) (lf 69826975031351) (lf 819738698689306648)) (node (node (lf 1384489) (lf 1157559254183215118) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 13556662346) (lf 1744981) (lf 1744981)) (lf 140204578889919) (lf 1135006070465912884)) (node (node (lf 11879702673) (lf 1157559260625666158) (lf 11879702673) (lf 11879702673)) (lf 14832853205) (lf 3408159) (lf 9150666008041444212760))) (node (node (node (lf 43433863553039) (lf 9372026940224896368670) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341791) (lf 1107963581578231822) (lf 4228341791) (lf 4228341791)) (lf 69826572574767) (lf 3457393)) (node (node (lf 85837127663781805736280076) (lf 8855392031758801862734) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500754599946) (lf 1107994367903711258) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 66528306077753) (lf 837755297094647836)) (node (node (lf 128104984289445) (lf 127554154201110) (lf 128104984289445) (lf 128104984289445)) (node (lf 103367511432038939215151126) (lf 134156257230956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139) (lf 1135019264605519907)) (node (node (lf 93091568025198314593222676) (lf 1125974681820807176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8523603999) (lf 3506477) (lf 9297870667660967264284))) (node (node (node (lf 82209907429036952849072136) (lf 9371927868729675431980) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516145) (lf 15838576660) (lf 516145) (lf 516145)) (lf 62129856946281) (lf 3506553)) (node (node (lf 122058542678175) (lf 9372063002007264231514) (lf 122058542678175) (lf 122058542678175)) (node (lf 14832738445) (lf 130852890460196) (lf 14832738445) (lf 14832738445)) (lf 1702429936701104186) (lf 1144001175226966046)) (node (node (lf 130304812884133) (lf 1157552658589745188) (lf 130304812884133) (lf 130304812884133)) (node (lf 16711885015) (lf 1107996566927065162) (lf 16711885015) (lf 16711885015)) (lf 3211529) (lf 1135026961187029027)) (node (node (lf 16577454263) (lf 1071931485487513608) (lf 16577454263) (lf 16577454263)) (lf 2105567) (lf 3260743) (lf 8043600157037493141532)))) (node (node (node (node (lf 145138219417609) (lf 9372026939125384740892) (lf 145138219417609) (lf 145138219417609)) (node (lf 16711622809) (lf 1044912086343893004) (lf 16711622809) (lf 16711622809)) (lf 16175145129) (lf 3539287)) (node (node (lf 1252047979033067543) (lf 9150512902146787754038) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105505) (lf 15570108438) (lf 2105505) (lf 2105505)) (lf 136905641074869) (lf 783705504496336912)) (node (node (lf 11544101029) (lf 141296639574028) (lf 11544101029) (lf 11544101029)) (node (lf 7583965261) (lf 1044926379995054118) (lf 7583965261) (lf 7583965261)) (lf 9445872513900345000124) (lf 1144008871808360492)) (node (node (lf 1071961176664227982) (lf 111056177938465) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1126021967399051466) (lf 3408153) (lf 9372080975723843518480))) (node (node (node (lf 112710479126669) (lf 9297996769550045495326) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685107381) (lf 127552879132686) (lf 12685107381) (lf 12685107381)) (lf 1639378441600868396) (lf 3178857)) (node (node (lf 32437673615371) (lf 9150566947541339553850) (lf 32437673615371) (lf 32437673615371)) (node (lf 1908935) (lf 671770) (lf 1908935) (lf 1908935)) (lf 140204444672215) (lf 963853888912646168)) (node (node (lf 57727112224777) (lf 108862456250388) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544308438262711230484) (lf 134153975529546) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9445881521099197104318) (lf 1116992771199516707)) (node (node (lf 16174686381) (lf 78074452492296) (lf 16174686381) (lf 16174686381)) (lf 16980353237) (lf 3309861) (lf 6346391615862070296604))) (node (node (node (lf 96217938927759) (lf 9297996775047603634216) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341871) (lf 213012) (lf 8523341871) (lf 8523341871)) (lf 1648386740367253550) (lf 3178869)) (node (node (lf 990895282853224588) (lf 9371909873022863589454) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119860593524939) (lf 135247849734170) (lf 119860593524939) (lf 119860593524939)) (lf 113643749955257345633878072) (lf 1116978477548199964)) (node (node (lf 8560118009301034123428) (lf 130852689133590) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122060287959238) (lf 135255903092846) (lf 122060287959238) (lf 122060287959238)) (lf 3260675) (lf 1135020364117164099)) (node (node (lf 16443220149) (lf 747672310437429256) (lf 16443220149) (lf 16443220149)) (lf 14967038111) (lf 3359031) (lf 9371702679952213475356))) (node (node (node (lf 6493974569610265067656) (lf 8043618181331607306286) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1056825) (lf 16778215444) (lf 1056825) (lf 1056825)) (lf 111225898279995991730552880) (lf 3244411)) (node (node (lf 270367) (lf 9372081032898448162936) (lf 270367) (lf 270367)) (node (lf 61028197556295) (lf 891802891676336164) (lf 61028197556295) (lf 61028197556295)) (lf 1144052860663316666) (lf 963862685005709347)) (node (node (lf 1062946280693858444) (lf 13557309514) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564368537) (lf 1126027458379579474) (lf 14564368537) (lf 14564368537)) (lf 3162383) (lf 1135039055815114819)) (node (node (lf 1515577) (lf 9395421196) (lf 1515577) (lf 1515577)) (lf 2105565) (lf 3244363) (lf 7822257242551085383708)))) (node (node (node (node (lf 92369178460297) (lf 6862963501421172195358) (lf 92369178460297) (lf 92369178460297)) (node (lf 16845873339) (lf 1125976880844521484) (lf 16845873339) (lf 16845873339)) (lf 2056429) (lf 3408225)) (node (node (lf 84628054252200188107210772) (lf 9372062982216054931510) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 680003) (lf 16509747222) (lf 680003) (lf 680003)) (lf 1135043461982617780) (lf 1116971880478433296)) (node (node (lf 1324083581899038754) (lf 1157554856002420748) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 16174948559) (lf 111063962566726) (lf 16174948559) (lf 16174948559)) (lf 69827243729007) (lf 1080959575597277230)) (node (node (lf 7583703087) (lf 1157562556744679498) (lf 7583703087) (lf 7583703087)) (lf 6241869909) (lf 3522841) (lf 8043483061248158040088))) (node (node (node (lf 112160656195725) (lf 8043708244528061857822) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685058221) (lf 135249460641806) (lf 12685058221) (lf 12685058221)) (lf 16980484269) (lf 3178861)) (node (node (lf 10404368998033204142090) (lf 9298276008120105762874) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1777801) (lf 16375513114) (lf 1777801) (lf 1777801)) (lf 139654621749462) (lf 1116976278524944408)) (node (node (lf 92919941079177) (lf 141302814277652) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 15838576722) (lf 1761367) (lf 1761367)) (lf 1056893) (lf 927843783054745658)) (node (node (lf 12550856885) (lf 74768535699464) (lf 12550856885) (lf 12550856885)) (lf 16980353181) (lf 3260711) (lf 6862900449926877265948))) (node (node (node (lf 113261375783055) (lf 9298140890235679752232) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325087) (lf 135247849275412) (lf 12819325087) (lf 12819325087)) (lf 140203907735759) (lf 3252619)) (node (node (lf 52228882915351) (lf 9372081009808703979598) (lf 52228882915351) (lf 52228882915351)) (node (lf 59928551710733) (lf 1126034055449444378) (lf 59928551710733) (lf 59928551710733)) (lf 9445854497302812229816) (lf 783713201077731358)) (node (node (lf 8560118009301034107016) (lf 1318938) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 135254830145734) (lf 909835981883523142) (lf 135254830145734) (lf 135254830145734)) (lf 3326211) (lf 1135023662652096579)) (node (node (lf 1499191) (lf 129751499767816) (lf 1499191) (lf 1499191)) (lf 778329) (lf 3408193) (lf 9297933718055750565916))) (node (node (node (lf 7674638256168252833928) (lf 9371873826633658515502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564849) (lf 213014) (lf 1564849) (lf 1564849)) (lf 9445818464107209818288) (lf 3441021)) (node (node (lf 1319071) (lf 2105377) (lf 1319071) (lf 1319071)) (node (lf 61028197523471) (lf 1071946878650302500) (lf 61028197523471) (lf 61028197523471)) (lf 68727732019293) (lf 1134999473396146216)) (node (node (lf 1433647) (lf 15570575464) (lf 1433647) (lf 1433647)) (node (lf 67626206978075) (lf 1099009158747635794) (lf 67626206978075) (lf 67626206978075)) (lf 3457297) (lf 1144050653250650147)) (node (node (lf 3825541145) (lf 91268860657676) (lf 3825541145) (lf 3825541145)) (lf 2105553) (lf 3457357) (lf 9150422815860589019164)))) (node (node (node (node (lf 1812062219) (lf 6863008537417445982238) (lf 1812062219) (lf 1812062219)) (node (lf 4094124077) (lf 9529671694) (lf 4094124077) (lf 4094124077)) (lf 2056395) (lf 3514795)) (node (node (lf 118759605141657) (lf 9371864826031473524794) (lf 118759605141657) (lf 118759605141657)) (node (lf 1468220762757849154) (lf 891802890870751258) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 2023543) (lf 702645107102547992)) (node (node (lf 100067236446375) (lf 10805690382) (lf 100067236446375) (lf 100067236446375)) (node (lf 1712273) (lf 130855172161606) (lf 1712273) (lf 1712273)) (lf 115457138711704186097745982) (lf 954862082686615587)) (node (node (lf 7583703081) (lf 1157559260223012968) (lf 7583703081) (lf 7583703081)) (lf 6241820701) (lf 3440925) (lf 8855193843688383250456))) (node (node (node (lf 1171471) (lf 9150566932148176764958) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 9224281842053018107918) (lf 16980091053) (lf 16980091053)) (lf 139104127393965) (lf 3244399)) (node (node (lf 33537051025429) (lf 9371927886321861476428) (lf 33537051025429) (lf 33537051025429)) (node (lf 50033081278475) (lf 108857154650138) (lf 50033081278475) (lf 50033081278475)) (lf 139654554370230) (lf 1143997876691820568)) (node (node (lf 101716168335497) (lf 141303753916436) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834326425623) (lf 16778215506) (lf 47834326425623) (lf 47834326425623)) (lf 2105597) (lf 1144016568389754938)) (node (node (lf 12483739828) (lf 1044909887320178696) (lf 12483739828) (lf 12483739828)) (lf 6376087583) (lf 3457321) (lf 7895918118056491204636))) (node (node (node (lf 9346855575561) (lf 8043618180232095678508) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325175) (lf 13288128532) (lf 17114325175) (lf 17114325175)) (lf 17114718383) (lf 3408249)) (node (node (lf 34636696838159) (lf 9150666042126304673878) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027432139) (lf 111061680865316) (lf 14027432139) (lf 14027432139)) (lf 69827377979483) (lf 981871586225709086)) (node (node (lf 90673421238059478307602444) (lf 11006148641) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973385241) (lf 1044946171204354122) (lf 5973385241) (lf 5973385241)) (lf 3482023) (lf 1117010363385823299)) (node (node (lf 12416639143) (lf 891787498513547272) (lf 12416639143) (lf 12416639143)) (lf 729121) (lf 3522881) (lf 8043564128240474112028))) (node (node (node (lf 46732801187861) (lf 8043618184630142189620) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548465) (lf 134148203429910) (lf 1548465) (lf 1548465)) (lf 68727597867093) (lf 3359103)) (node (node (lf 303139) (lf 137449759055994) (lf 303139) (lf 303139)) (node (lf 122609439662223) (lf 11140743206) (lf 122609439662223) (lf 122609439662223)) (lf 114852675792889672658419804) (lf 918828887084204067)) (node (node (lf 131403519221927) (lf 15973228654) (lf 131403519221927) (lf 131403519221927)) (lf 67626072694859) (lf 3277077) (lf 6862891436130552741904)) (node (node (lf 12416639145) (lf 9395912716) (lf 12416639145) (lf 12416639145)) (lf 1908841) (lf 3227987) (lf 9371864809538799108124))))))
set_option maxRecDepth 524288 in
private def p20044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa24019893901461e8404a894c81d3150429f849281c300c4003853d0a82225c1f9828f05120d845f540338a7a150c44a853f1132109c42e8bf30062001c2a088970a660fcc1f7828f05120a0c14c889308fe0d741ce803307fe133c32f855b0c0e0cbc05187a100f62fd2019c53f0a7a226414c8893073a150444b835d08fe150c44a8031000e109c42e8be90f120c4c07a8bdf0a660a3c14682890506055c0aa810b024a21f424e8227133e119c4d3818502e2249c5ec80330fd201fc4ae80e90b3a036c411403197be14f42a088970a86225429f8899051a0a2401883ff0802212c070890902ae109c212885d1116042c14c887d093a120448540e18a7a150c44a8541112e00c4200884b0a7e2264600801500261e843c480f30626038444583a1084a157401280690ae6156c2fa82dc8abb14f42a188950a7e22642128bdf122e00a45ee40e18a7a150c44a8541112e00c4200884b00261e2400a87a11806300407082990aba246442e802717bb2f6c3f449198a7a150c44a8541112e10044258bdf0a7e0a34141817517ba042c24e455d8a7e14f444c8541112e224c23f8bdf0a8622541468283122e2464213849d10ba042c0ba40e18a7a150c44a83130a82225c1b080f30a7e226401280690ae615d42bb855b0aba157c2e285910bb6186c04c80e10fd200cc42e842704560572070c53f0a7a226429983e7051e09ec1d2822d07c209c407080e7104500c65f98bff00612fce29e8541112e0fcc147828917e500c629e8541112e224c1ae853f113211fc2a1889517fa1094445842710ba2f7c299828d0506133c330855d0aea2fe44838be912161e240d0849d006205d4085841297f314f42a0889711260d7429f889908fe14cc26786650abe16fc330855d0aea150c44a8bfd084a222c213885d17be0a341418c01006205d415c8103133e04c424e810b109500c601280310f1203d45fc4bfd97be2ff2601c1f903f6212c00a87a09803067c0d0884b00261e225ffcbdf0a7a150c44a853f11320a64445842517fb242415c899c97f706845fcc31300d12fde0d0831308e12fd63f4803301a12fce0fc81fb10961e8400a80a297e308b41d284cf0a0e197c5f7c6750ce52fb65f4878900122fae05187a097d30fdc147828d006201da5f3cbe110f92f8e236803f0886062a5eec53f0a7a22642a08bdd112d2f8608581d48b2f158c2cb4bdf97ce2f8c20b8be108fa14f421182e917be222a5f3c5410a7e105c5f18be10926150c146828302d62f9a5f1c53d0a82225c29f889907e60fbc5f1847d08fe0cd4449493f927e130c49b4be7853211025f1cbe70a8614fc5f14be797ce108c29e8541112e150c44a853f113214cc1f7828f050603443f483a5045a141c339855b0c86260c24982990882222c085830f1096067c200847097cf14f42a088970a7e226443e849517cb12044c1489191220f144114be382d20ba42204be185120a0c13d81d5043606fa5efc53d0a862254187853f113200941f7828f05062f7c06687e897bf0e84299822d0a0e19e42af85f705b92f76449847f13052f6e1f7828f050603425ecc9270a7a0fdc147828d121601d402f878897af0a5401082c28acb19ac2b2411b8b66046a5eac1c502112f4e29e83d107f51f5e20684da8fa31f44111821f0fad1f463e8822b0ff116762ce80c897870f9c5e140e984f60f9c0744bd181f203325e7c1a302e12f361b5833488f7150c18e847a9797150c23d4bc9874e0ea414d4bc78bae09c2228c46708a12ede5db8270978b042c0ab4bc3860a10741844bc18ac618825dfc55d0cc116761f0859d0cea185a5dec6750b892eee33a86068c3b158430e83e0977308ac1d0842b02be0b742e385f98c3e17e25dbc5d50cff1a0433f42c985920e2a2c3c66d0b0d2bce57c838115e52ed61b884d8976702e42ff85998cae16625d8c21903ca06fa489c41109b524460d582370216244c4888290975f06ac11b810b02d525ae07d8bad07e60a422cfc0c9038e167c2e6c6630b9924b64b4896b052124ae495892d0521028607d837301412eb607d80a09757095410d45b58a8a17fa19dc5b50cae15c219cc33b06720f82290c5350a412ea613886470c92176a337c6570cdd182e340860a8c6f19ac31b46298b66045a312c62507f918062db858b8c82162a2f7c5430a7e14f446b844711a517a60bc89208b77184c2f445598ab216ea2d8c5bb054a15642f545ab852e16aa2a7c54f000916ae15283250aa3179433685fc8a8b195c2f744978ab216c2191c2970a8214fc1fe86230c5215142a885ab0c02041c19181c1064e125a5d3c2e305352e9614b83228afb19ac2be46038c26180a5d0cba107f92e8e1fe8323174318a45cfc6410c0116ce1fe85b30cda189245dc2ef08ce22ea5cec0bd01052e6e31483fc973319ac2d5454d852a15322a5c6570a95235625288d4972f150429f81d109292e1e5c382c68be3184c2f8454d858a17bc2a68b958a9600125c3cb870bdd2e4e5c485ec97230a541fe45498a9216ca5c7c41f12e22e3c4ac455587fa18ac2a9c5550aa600125c7c023052a04041fe862b0aaa154c0808004971b17942a4c5490a8f151c0024b8b8c4a2e2633685e4970f15345c2c62707f92e0e1a784b6970319b42d9498985260a544c44b7f820225aa5bec979025625925bdc1010235) (ReplayFast.packedGroup 6 0x24d42e58930868703c41d1802900d215ec2bb85e10c9218842c983e106860262339c5610626068429f853d0a8223bc1b080f10cc2199c331861f0aea1654034809b005201ec462829911b10ce629f853d0a8223bc00887ab06c20ac400380f108fa158429983f307ce24dc4cc84cf00f6198433388d90cc6187c14c86190b2a231404c830f07460ce4264c34f11c10046158800701e211f429f853d0a8223bc2b08533002200543c7885b03420c4c20089991316172c26486610926198c14c8575118a00a403445cb8a7e14f41f983e7093e0cf42d1c34d11c1158e2a0853f038212520cdc3a50b96066c283455b8a8614fc40780ba89ff158429f853d084e009c40940cf8a7e14f42b180cf11c1066e33d816b8c3e168a067c08912a5031e141827b10a6086c1fb83ef018e107c20b82ea818f137423e80c7172e05aa063c56101760c3c1f78283051e033c2a185410a7e14f42998441018e214448b881110261f6441183a109fe066c3c186730ab6190c23884010fd21f3a3e4c835101a1fec05987c8906b20d441880a71165214e1f783e710a60e3442983ef07ce107c1c5485387de0a0c14780cf0a7a21744ac885311661fec05386811061214e14183ef051e033c29e8853101a1a0441a48538a7e14f405688531025217629f853d09dd214e271898690a3256c48b80bd1271212e5d48470908f15842a0853d117210044284835815a0294421416b851a0a0c0b58174904700a401587d881d30a64074480f8882031c48b47ff87e60fbc19a47a981e60e9403c85ca8f4b24fc49e478d8a8214f40f484b88b7f19242df47898a8214f425c45918cc61642340c3e7051e09ec07345d98bb209c22b0c53d0a8600cc3d489430a7e23b42a088eb07de0a3c1418681110a12042b0893d00f2033440745618066250c29e85430f521584340c5430a7a0f9c147827b037200c40738085108d197e2a1853d07ee2f0c232465581e6026c03486078b22198c2ba430585c60c122e7c6810b9d175e30f8594832f065c23845cb845a03222e2c28d05122f1214fc401053d16962c886630c31157e2af85768b3f1a042d245738cda1952135c1370221037e13580c78a8614fc29e80c701be23b22b1c5410a7e14f447784a511c1037e214886a818f150c29e8425085621a205dc0df018e14f42a188c10a7e231405d842704d6218205dc0bb0572031c484853d051a0a24141827b129a25ac3d28095127115762b1857a853f002448340bb81be02ec063826a8177037c063853d0a82230c29f88c50a862304146828910c2109c4ce840110a6055c009878d01761ffc01c8bda84570a7c0afcb8b07f9037e2a0853d1186150c46080df10a610044bc85410a86104c06fc65f004a040c29e853f118a150c460855d000e004c3c680f503420c4c03485730ab6171406f888102162184213822b02bd037e29e855d002a1e94009878d0a82230c29f88c50902037a2aec65f0a7a1504461853f118a0fbc14782830aba1204440810b019a00ea2aec65f004a040c2a0853d118614fc46283f3051e0a242c787ff00760e94116810b110207d42cf80790ab9167e078859e8b1f0a3c1f782830199037e29e83ef051e0a0c06f80790c0d037e2a0853d11860d840fa853f118a089c2a188c10626068407a865f004a040c29983e7051e09ec0e385cb0ab615cc2c785d700ca025c138803f01be03ac41a465f818e0a3414181710a7a150446185431182197c20088530fd21e34063853f118a0fbc147828310c2109c48b80270f111fa61fb828f051a004c03b478981a21ffa32fc7890a7a15042a183ef051e0a0c06887ff082614f432f88810f12031c29f88c50a8623041fb828f051a042c0a6886100ee02ec3c647a18a86150409c84128cbf031c2a0853d118614fc46284810cbe2e5c4d1465f8a7a14fc46280c70a86230414682830cbd1e2614180c7051a14f42a188c10a7e23144ce865f884e05c443046238c460ff2063c5410a7a230c2a188c10a7e1104063865f175e104c429840112f1197e29f853d0a82230c46288810ac22f920b5c53f0a8605ac22045618a8214fc24a40c7804a14fc2a1844102d21584211853d07de0a3c14184170832031c303c0cd0ffd15862a0853d118614fc4628289050611f424081d51101031e29e853f118a14cc1f783e7050609ec07883a5045a141c33d85610b46031c10d838f113e02b445f459d8abe191a2aec0a30f4905ae146828302d509ae146828302d902ee05d8159084e009c01e891681c3150c2a080150825014608181d4809f042c0b6403387e60a3c144809e80630fdc018800707e6013c15d83ff0a7a150c44a803311160c3c29f8899084a0e842a088970a660a24141855d004a0b742fa85f70ab6157c321867908e209ac0cd819f0a0e2174425847d09022f9a027cbdf0a7a150c44a853f113200cc445842511f60c3c1d08031000e150444b8533051a0a2413d82af133a10044258155024a157401282dd01c217d42ad85730c2e190c1f0804f0f1206845f18064809f14f41fb828f051a01d4028804f1121157629e8033111600c400383f7051e0a3403b855d0f1100ce14c853d0a862254019884b0062001c29f889907e60a3c144859d084e2fb442e459d8a7e14f444c8541112e224c23f8bdf01d2268a019c031000e2f7c29e83f3051e)) (q (ReplayFast.packedGroup 6 0x25b22e1c4f3002116ce33685e505430a4c15045b18a8214f42b088e7080221621c7c3ef07ce0e3a2d2c5170f91168e2a1853f0ac2238c27088ac8b2b0e1c28e86110c3e1a222c7c2930b622dea2bdc53f0a7a233446784df119113fe29f853d09fe11bc45584df115115de32b863e89ff14fc29e84ff114d15c62bb85708af3223425188ca8aef0cf41a289448ae3266c19f89528ac72e84192455b8b660462229c51708a5152e336863c89ff236c27088dc899318b41fe446f89ca138c00844618a7e02ec44e84df1135112e42f84e110c90f2e22584490ac10ea63138b90868704043144047808a011c40d431987fa2e2c150430f8986260a026c0d3009a00142a58570861703c403d81f701350c261208510860b0c641d483fa851f14ec23741f989220ebc28741978a7e082424684d681a303e4068418d845a1412019c201006503a61b283cb062a0fea066c0f500520e8c06440a381e208a401380c880e707ec1b083e10b4a025a019c369013d00460398033002214fc29e854111de0a3c1f98289127a0ae405187ab01d22364241888703721a0444c8929010a2122039c0330a7e14f414783f305120ae405187ab01d2236403d858f102500ce039803f0a7e14f42a088ef0ac20a3c1fb83f307de0a0c01980e911b20d740cb840110b60aec0098015000e06343c787ab01ea0c4c03381fb0aee19242c9809b00f603344094197926e14f429f80e911b200444cf8329133103a600887fe806714f429f854111de15840cb840110b60ac4008828f07e60fbc1418033066a03a406687ab11b201ec40941978562241c29f853d051e0fcc144893701460d0c3d540c7979a0a6a039c073055e031c039853f0a7a15044778561051a0a240cb840110b6067e1588156832f00444cf89670a7e14f41448283033d03860fc8130818f01cc29f853d051e0fdc14680c70f1e0ac403a40c780e60ac4039853f0a7a0a3c1f9828901461eac07080c71206002442d82af01d3004429f853d0a8223bc14682890f4a1e340aa40c78a7e14f4147828907e6028c3d5805d00e6150447785610b1e0abc18280c681c314f429f828f05120fcc05187ab02060fbc14180d10612204c03d807911b2221c070802905322312070c53f0a7a0a2413d89010012216c14c89110ab501ce29f853d051e0fdc1f983ef051a0a24141807300ea1e3c07480a301a21eac409830900f6065c46c8299057623143d0802901c2156c32f8415179d0c26487890300be2472074c53f0a7a0a3c1f3827b01d203ac424429f85c600da074c53f0a7a163c1fb828d051e01cc03a878f07e60a2405187ab053e002442d8305123a24c4021804501d221ec46b846112750a7e039853d0a7e0fdc146828f00ea163c1f985410512028c3d582bb0a86240c182841280e714fc29e854111de158414783f307ce09ec00380730802216c0c6801500261eac3c780f303f60d84189829f00d215dc3248593013203ac424808709910c16008853f0a7a0a24141881300f601e446c888705320754085803c853f14f429f85610a8223bc039840110b6004c3c780150f560634003828f07de0a0c012829f026e0384221830501a2204c013807910d6042c4434305804a1584189853f0a7a150447787ab06c207ec07980110a66026c2ca861f0c9611b45ed881309fe00a443588c502160a6444388d9090624f214fc0250ac214f429f854111de01cc200885b002a1eac1ff828d0512053c0cb80110a7e14f42a088ef0f1a1e920cbc0110a7e14f414783ef05120a0c06881d5102601e44434073857206342b0853f0a7a14cc14783f707ce0a34491898b01d2065c237831306160c3c3c788d7118a0c1403941978022267c0c680070a7e14f42a088ef05120a0c323864d0c9217842e181970f56005442d81f90262040c0cfc93703aa071444341978b26199447c898b0a7e14f42a088ef0a660fcc1f381fb06c2133404c849f068a168a0c6c5610a7e14f40cf81a110b6004c3c740e98a7e14f41fb83e708860bdc18488d681c30fdc1f3828d04f60c240c6853f0a7a235c2b0887b089214fc29e88d70a8621ec23280471249037e30f8578819f06841898064802300441ff847d0a7e14f42a088ef0a8614cc14783ef0506033c07480d1102603843d581fb06c2133c33086630aea191406f87e90825037e078800707fe158429f853d0a660a34141878f002e06841898bf7029a037c03440e18022038406740e98022033c29f853d01d203843d540e9804a033c003801107fe11f429f853d0a8223bc2b0853301e607ec1b084cf0cc2198c2ba80e917f61e3a074c541019e00442a180130825037e013842302ea21aa067c011055e14fc29e854111de11f4147828907e6028c3d581fb00220ffc2998361099e198433186450ac2150c1f3827b069e2e5c2498299118a0c3c07480cf113207b4209811d10f6065c21180de81d3150429e84b680230a3c14183ef019a0042063c29f10b5004629e853f0ac6221c409854111de158414783f30512004405187ab018e03a401d85c510b6100449b8907068702544a443398532124a008c53f0a7a1504477801103f207ec42d80150f550046158800708fa14fc29e854111de158429983f307ce00443d583610672100442d80130f1e068418986730996127c1a688e10686231414c88d900f6) (ReplayFast.packedGroup 6 0x150429f89750af2124c2f286728457128411545b1866e03ba2bdc03112f90d564078430833704dc0874031883200c44b8415f838a041a018c031055e10540af896d05de26020afc5410a7a150c018841303360a34157827b082a061c08e84b908320fdc1f3830302be150429e84b907e60f9c1aa403192f200c40cd828d04f610543c681868063105c018446f8ab218d2018c031130d114e229884708de16c2229c5430a8214fc229846f09be22d445b8401109d114e29f85a308a6100442b84e11099114e2a0853f11ca1384457403189ba10640cd81770a7a0a3413d8971130a0a5420a8187130222a42b0857b071e172c46084ff05520bb42298577117210042528b850062047437c48b98a8214f4473846f117123061f983e706a1172e141827b043515ee26e83f707e60fbc1f3896d06060bbc1c4834d0b9615ea45fc8a9130122ce2dd82a0833710640cd48ab803e154a451cbef0bb518fe15789788337066c2a0853d097226140cd88a30a8214f425c8125082e0a34144828304f622a4018892d03b2250a0cdc4170a8214f40cd84b703d20cdc4b88987052a2dfc5cd8b9f12ea12a61bf80ee833710544c0863f055e25e420b898703ae12a44b88985082e0fbc1f3851713062e5c1c4897512ca0dfc2d88127033512a631f8417055e150429e8979115626544cb84c30a2e1de425448ab882e261c14a84a9130921e622288788953150429e84c30a2e12a43bb8627173500b600c802c8bd30a34144828304f617a449648a9930e145c4c248778c3610222a4c549023117b6177886c85870b0c2d9c5b30bd921b64b280ff0631057e0af89848ad715ac2f5463f883225c420a89810c7e0bbc4b6463f882e18fa3a8c137024118fe43683f7082a0f9c20c8303131225b44c3853d0c7e1d4418c463f850609ec223821b0c7d21b61fb841507ce10641818417130e14fc43a853d10ee0a0c13d84e1043621b2451c41513010c3e1878984913f080c26c489d847a05c244cc1a908ed225e0c4818b034a048a00ac01504162eb244ac4c30809224e02d80551123069c03b488f83720432446c949128e0a42445c50317de2f1a443c1d9023122160d581709103039c02d487d846e068c148431b86362f2a43dc295068521ae1b7809e90cb06bc23b45b78c4e16da430c4fd0736177a42ec159021d216e19e82a290b30f3c1a8485382720482428cbb70a3d0c8e32b8322909311ec0d98835835e043a411c2d10535204e26084929023080c26b480f8c6e188a406c14102410ea6161854507511ffe2da8ba48ff7119c203413d827a04823f4c32906411f6614d832717491f5e09481048f9f0bbc15245a98b5209c22c5c58b011d1eae5c982c68c6318c432d47a585a21e3e193829a8f07130c24346758c620ff2339c3270cdb0a8c335c5510641074e0e981350221198e1db824101a11986173829a8cbf04bc0824657866e0bb415446518c0616ba2b6c185024100b602f8b950ada00b2327c5730955192611881708c8318743444639852e0012318c603064118be5c482a286470e04077419b81fe0c8a039c0f300e503c6078819a8c3f14dc5f8430b86be0c2a0c6c5370319184e2a087d68c23150448944cf8a72133a266c5390999032607880c88a3b14d428e451f8a6a147a28dc5350a35018e07a8062899714e426545018a6e1402082c0ff02090a8e14982a2820f03fc083406981ea01a2032c0f500c911c629d8470813703cc04d409781e6025a04cc0f30131140e29b85028a0f14dc28345058a6e1412161c29505850b1614a82c485830a5416042c7852a0b1a236c53b08d9174e30f86108b53187c2d440058ba600122c1c5d30b0515ae2e9856a8b1b184c2c645818c2616022b4c6130ad117de32485f68c1b198c30645d18cc617422fac6750be918ae32086508b3719042cd457f8c8215fa310c6570c7115b632b856c8c3719b431845678cda159a30cc66b0c9d185e335862e87fb18ac1fe43e18c420f8230ac61b07c1177630c83e08bb7185c1f045958c2a0f82138c5dd04e1155e2ed8270800b155c00243258a6e0ef426f839b0b290c8614b832081df0a5c19240e381de038a033c0f500cd04660808118822f040408b42a585260a92072c0ef01c907e629f81f88cb315045da43098a7e0c22323c231179d033e07a80ce8c8b14ec5fb45ef81fe2f521e5c3cb0bdd01de07e807680e303f4038406f81fa01ba03ac0fd00e9032e07c80ca81d703dc07540e781ee039a23cc54308f111de2a1847688eb150c23a44738a8611ca04ec0fb0139027e07d809e8a2714fc28944db8a82136a298c53d0a6113662a084d889af150426b44d58a821352269c54109a514be29e852e8a5b14f4296452b8a7a14aa294c53d0a51144629f85108a1f14fc287450d8a7e1432285c53f0a1500ce07d80328b7b198c2de45df84e20f845e085de8bab175413845e184e217842ef462d86020aa20c7c06b007106260c48277031d15e62a0853d07e60f9c5c1415f8c5a150429e857882370a4c080815f02360a920afc2930202057a08dc3cb023518fe2b085430a7e228c27088d28b1f150429e84b9096e075c19b858e8c7b0d14152404d803e0132316c5410a7a18b446a80308c5b1284253888e8c53130c25546278c821962084c0ff021115e62bc88ce8bcb26142e5c975067a))) (q (q (ReplayFast.packedGroup 6 0x7dc033c0670abe155a072c08503e216a407244e581ee03e427284e104f5137e07b80f909be00c6018882e91170cf43f4488390ba17ac150487d86d60a0a1d5c3ab17a121ee1e4834e86df166405b4207840e0dbc5d6487986ba11fc26548758a5a21ce20d853090e30f3c073486d8412123c26d4867803e0012431c33106660a0a42ec10100090bd601082f490af0c54154485582e60e0c5d942f5852a0bd45c3484f83a2126a423c4930412126a2d6c2e3059d15fe2bf85ac908b0ebc418c3b30535208e0f08819839606fa40bc297174504160ad8104901f074408847fd81fa03dc02a47af85fa01523d5c96f0046255a3d3c4d109290d5627983548f4316442ec40e3878e0944071478d977e15d23c4c08512811dde03e810688e70814239476d82d2044a0b9c38301dd05be0b7827f02e507f60fe81108c0f0684189828e86af07ec1b080990c0e019a1a9c35707ca0d4a3b3c043049a03923a6c1ff034a04740aa474783f6132a3a0c3831749059e1f183ed060d058e0b38163032505860b08165032507e611d81f88e170aa4232841b07dd1c160d486108dff0d9c26946f9867e0c82239c1fd02450c5e18b84728de3048c12d81fd00211a4e10081228a871a4c2a186f08d670f4412f852c8d4306a45e5468185520a261e482888ce7228c281411b82361e0a31fc1490221184618e84788bdb04dc2e545e9830a04922f2c5e30c2e1fea2e5c10f046e04422e2c1390245170e2e187410dfe109c3a345c38b8610a4212870a8b871c14215876c8b6b12e425f836709b516c61e8852e8b4708cc01a456f809600342b2856e8b1f1cbc3ae84a70eed15ee26180950d6d15e604a800e8ab70dfc2ad401586e600522b8c41102ad06b60d681928ac308fc0c9428986ca0a222adc2c70b6a03ba2a1c0090d65150617082ad050514fe1e98315060d14f60d5823103250b26080896907d20a1c07e80f701f20a041f8828b04f203ec07f892b12c2255c4a08533120a025434f86a1017a034c0538915123e1ac401b82c900a914ce07e80fb026e005a27fc31708b606a423c44c7863a11ca24ec295170d11be0e881be88c301ac0c7803708a708f45e8445186ce13621efc3db07ba0f7c270824911150fee106861087e72ef40ae41f583ea120426543ef879a097c25a852c87cf0dd41078bac879704b4204846f02310e3e0e781be86a30dd404f4339858211da182c23b0583106c2884291807600dc0d68074851b05040f181228023004443e428980220c12074c01101d10a0e00883fa83270a44008c193083e004213dc5b3108100c605387f8802300c4008897c849f21c443984df10dd046e3018652817719445d240118582261c127801109e6137c05d85410a7e0ce44c140118886064c2a0853d051a0a24141827b002222fc25b84b9066e075c1a883cb0f1a24b42f482fd023625b21a8c443002222fc146827b07ce061c1a882ed071d0f9e22180110f1a22fa1c7c53d0a8212dc221828d05120a0c13d8187125a0d442c782a712d90d461e584c6849f064c22180310a7a0a34141838f049e22fc5cb8561002202ec0b6842706a10e3e2a0853d096e1e3419b8b7f0a6625d21a8c2cb10cd0b060c9841d130106ee09b81228327250c0c9898108360b020c9c57b0326119c1c7419385821a040dd85430a8221141a881bb0326150c2a083f30512237c1588087175a1e9a1a8c5410a7e14f41f983ef07ce0e2c1a884ef037a12e2187c6250c361fea0ddc2c10326150429f853d07de0f9c1c584ef037a06ec3c48495055e0c3c4bc444b8ffa20cc052889a87ef1ebc40c80ad102d0b061608986871f18fc0c94389824e1022160c193055e0b0205dc45101750c0e080855a858325e4018897d07de13741f3838912e2064c2a0853f0a7a25d41bf85cb08a6168c16084f3084a109c4c1846105620a6424e85c50896219a160c19312e214fc3b3838f064e208c14a8b850a8a2e6c5cf830305810e3e14a8ba286070bb42d882a88327064c4bc830312e2150c2a08413024e0e3c0bb887a871f0e3c01883f7088610821fbc5430a7a0fdc176846513010fde4b8838f12da261c4ac82a100460e143d5438f971e0c0e1fb83e70b860c0c20d898712da172c1c783f307ce0d3c2bc857109fd170e0c98979051a0a24141827b125a150c4b882950a7a1e842e18465030a25b449082f110d9170e3d08971052a25b42f689808b6722c4052880a88c314fc05d88bd09c211822bbc023058d158e5df85dc8a670a5c2b144c78022150c29f887910e911462b08425002110c623387068633119c093889485ab0d042b142d3904e207c04487988587137c418424f930e22fc2e18982832726244b885e50af619cc0c9896d05860b4c168824e85a70b4c49082f10b662f5a169c53d0a86106c232817707fe06145bf828d05120a0c13d8987125a13cc5c283430c42049c5be885d08610b0e4b689710bca2624176824f05a20b0c0008318849f0fbc063419387ee0f9c181867312e215ec4c486f912da260416a82d30062150c2a0853f0a660a34141846705de15843a688d111a6131c262842b090213f44318883170a18940b6810b0aee2e2442a84510f9e064c12783c111ee177a37cc5430df225b445d89808df325b42a185410a7e260423382ef11a2234c23f8299118d19ce4c185e592da) (ReplayFast.packedGroup 6 0xfe4045880b09be20240fd836103ba2f2c40383f10502144420d821392fe25dc233897a83bb03e4404853907e20a04288851308fa03dc3e0824701fa1e0407683f905160ffc20d84cf08ee19a440381a10bc2087c10e87d30fc6013c209408b81ee03e43e0824701fa1e0426f83f909e2088c045880903f60d8410984ef03ba0ffc1348199032a06843e987df100e1164432426989e213bc1b081fb0a6e0fa407682790bc219a4266849f10e507760fd853701f203f43c080ed07f20a2c5e588070342178413880df0bae19f407c806101ee0774280850508fe0e8440182990895077607c828b07f22f2c403867d01fa1e04189836103f614dc36680f70f82018416480ed084a112c0ee850307c211fc24080db01ae132406780970b062e720eec0f9073a0772109c53701f203f43c080f70f8201841f480ed07f20a2c13c89a5042614b43e483c704d20ffc5e588070342119c428426981ee03e43e083c70a6e03f43c080ed04d2201c0d083130bc2177c33484fb099d09a607b80f90f820f1c29b80fd0f0203b41fc828b08ee110c28f86850d121a2c5df85e1099e065427d87df0c3a116c1868800842714dc07c80fd0f02018407b80ed07f2127c10983ff099a1974334867f0bc206640ca81a10fa61f7c403886508b2110c28d87c88427127c03089a50a6e03e407e878101ee03b41fc828b1796201c0d084250bc2112c334887903bb0a64401408b844614dc27880f701f21f0412380fd0f02137c03083f5050e03b41fc828b011613bc3e489a503ba2f2c26c84db1342201c24f847d08ce068428d86830d162fbc2f0850303e60e743f1848f1005077603080f901fa1e0415c890d001210443e6408b87d209e4045887481cb106c296408b81ee03e43e084df09621e243f3406187d203e413c84dd01ca14b40ee84b1095e018410984df04d2029440287e701162502134c0f7104220ec0448940842703dc07d83f10502137428880fd01da03e41fc828b10521e2c45887f30f46229c4448537074a08b4045835b078607c4125894b09e625442688bcb115a068418985de80c313741f482790a5a127c29783f10502144407b80ed01f60ddc1c1837d042608ac018853700c2029c13482d3104e0d6c1a3c5dd0c1a0d1a030c53701ee03f407680f90f6e1dfc3f287f1010a07c4125835b068e252c307860b09f2165c2ea859500c20262109c0f701f213d20eec0e507e20a0426e851101ee03e40ee821309eb02cc05684e30f8d084e26e83e904f214b424f852f01fa03e42d4821309ea09a4053877f06260c343fa84570fd913d6115836103f60fc414084dd0a2200c429b837d06ee03f407680f907f20a2c206861d07fe199c5e584cb09ea177c2b180a70efe06843fa456381fa03dc3c281a11055084e1f8828109ba1444018822b07d209e429784430a5a127c2b182128b5303dc07c882d014e1fda018c0f701f200c22b1c0fd01f209a4053824d0efe1f7418984590fe909a607e80f70f0a0c4c186882b08ae2092115c0f701f203ec3ca80a70f31084e133826504d20df41bb80f701da03e41fc828b06c2103430e83ff0cce192c5e584cb09e611b441580a70fe9077626e83e904f2039429784430a5a127c1f882810a2203f407b80ed07f20a2c07d81dd1796158c10988290f1622c43d188af115a14dc11681fb06c20684189822b0aba165c2f080d901aa13de06780bd012d084e07e80f701da084c10a84df014a20fc420878709ee20f22b1c0fd01da03e407d87f3101620243c08797100e084c10a84f78a6e07ec1b081a106261784115c6690c9a132c279846c83bb13741f4827901ca14b424f852f07e20a0428880f701f20ffc1158213042a13dc0ee84b59012029441f41dd89be127c07e80ed01f214e40fd8361099a197433286690b9e16742f08563081a16a405283c50786035c3c08801100a07740ca8463096a1f6a2d4c44301fa03dc3c38607032a20f422c881a8ac7110c07e80f70ac602943c38607061a20f422b88368ac7110c07e80f90f02181c186880708ae200227bc3f10502137428880f701f2148440584f712f5148605283a51081137e07b80f901f61e6c0528796881b14e40fd83610ac61332115c44301fa03dc07680f901f620a43c588b10fe61e8c4578537074a07ec1b084cd0cca199c2ce8607115a115c45083c5061a1872072c3f10502137428880fd01ee03e41fc828b0f92139426f878b01ca08ac0d0819d115a21341acc40f179508ae07c87f307e20a0426e851111620e9411680f710520f1c128853501da0fe4145835904e2178434586690a42127c20688ad17960ffc115840b115d08ae07c87f307e20a0426e851111620e9407b8829078e03ec3d180fd0f161ce429a82c901da12841b088a70c3a133c18684f304562284153898c881b03b42f0864d01f61e8c07e878b07ea0a1c18986070bbe0ffc1b084d9115d0d6607b8829078e094407d87a301fa1e2c29a83f5050e03b40fb81f103f607cc4268889115e21fc12788ad0626104426c886d093e12cc4528521114e0d64320424f87f20a2c2068bca81cb0fc414084dd0a2203dc07c87c909ca137c3f988b1045a20a41e3825101fa1e2c29a83f90516110c23b88ad088e0684189824f01f61e8c07e878b01ee20a4076828b04f2061c0c5803f01ca222408e884d0012)) (q (ReplayFast.packedGroup 6 0x133c30e84fd061a17843f6819508b61f72027c0f9005a029c1fc828b009e1fd422a8476809f022c07c802d014e08ac03083e904f202fc02780d50b520d643f2808512aa148c43a40d5888603f407c80a70efe1f740218313034214ec36380b1077e08ac16480ed06c2035430e85950b92192c2cf817b051e1d9c20080850a91035607c828107e20e6c13487f8809f00b405380f901160fa413c804e817f022c01680a707d203e413c845f009f14c4297849f017e16a4027839b09d21fe2027c02d04560d840fd80fd01f2029c3bf8313034214ec04583bf01da0a041f8828b081a177c30e84010cce1f2c265847d0a2600c43e88227009e1f8205fc3e904f214c407e80f9014e1dfc18981a10a760efc115828701da0a041f8828b06b202a43f287f1010a07c44a5835b129e119c44684d10a2625444308030811703f407c802d014e1dfc11580f704ce094406c80d5049a092c3e487dd0fca091c1ac87f50b520c4c1ab800906721f2a016c0f701f200b441480bf115a022c128824d0f92091c437408b81f200b43f980f710520fe414580bf115a11dc06085b3045a0e9422180fb0f46022c457836103f604c407e878b00c203b406d87c9078e147c344868b0c3a178418681951142116c43740db87f20a2c23b80fd0f1603dc41480ed048e115c43788a1032a0f1418685de81830a041f882c0817f03ec01687a3011622bc1b081fb026203e43f980fd0f1603dc41480ed05020fc414581a1062601cc2d985110182025c1128229017e030c43f885f0caa0024027884c818303dc41480f904a213a43e4409781b60c4c0d085df04e2030406280df0bae033c069809681b7068406d407383420d840fd822d00e6036e06e80db01ae09c406f85d709ed01ce11683a5062606841b081fb0bbe0f8406c80d50aba033c05e8072811704c401680fb0f4603e407e878b01ee20a403083f506ee022c0fb81f103e62134444887f049e0d6445687c906260f1c1fd80fb0f4603e43f980f7105203b423e848f091a22942d9839f06be19ca098c02d01ee20a403080f90a6a14dc47f87c909d216ca045c02d06fa0ddc04580fb0f4603e43f980fd0f1603dc414806107ea0a1c076828107e20a2c1388bc70bb2037c2eb8bef0b7a087c4268009061622940e3851309b616cc1ff840b074a063409888ad02060c4c213806910be00940ba421f805a0df41bb808b01fa1e2c030824f043e0c4c456437d81ee20a407c825104961f241ac888886ef03e401687f301ee20a414083f1044a08b443f83770b65087e07d87a301f21fcc07b882907ea03b41388bc70bae2fbc1fd81c7114a0e7c1af807b0bbe035c04b41c788fa122c2d983a50a05022e07e878b033a0684426824f115900b603080fd01ee03b407c84df011602941108787005a0f5c1ee83db06be0d6c1b08839107620fc02c80a90f9203240ee85e1033a06840e3881483bb0fd407b81f703e6205440e848f07f503261fa828701ee1a2c33e851d093e135c23e848b03b902a61f48279095e21d202cc0f701f2090c124882106b21f22016c0f70116029407e87870442137c030828701da03e4140802d102a00240ce81f701521f2402c883d0a760c4c033824310420d6441f84010192195403480790aea20745df85bd099e038423e8050819307dc0ce800901ee03e4140828b004a009c05e83f7013605d42c981030b7e0382033c1f7033a0024138821f01be032202cc0fd01ee1e1c07683f9051611dc22b8247106e016440d830d008e091447980668153137c0fb80fd01ee02943c3819d0012088407683f9051614d4124821f0bc209c405e868b01be01a41ec83130a3e20f42218476805b03dc04580a501fa1e1c26f806101da03e414083f1015200b413281f103f607cc410883f103a093c41e831306b21f240cb849f096620ec1e0851d0d1218742908377891a144a0cbc0f701f202941ac87c901fa1e1c189822107ea0a1c076819709b22044290884109de0ffc23e89ad0a0619e433d859d0c3a1464303435987d209e42588874805b022c05280f701f200b412282430492206c41087c90673047422f828b04f2061a169c28107e209a62748510848f0fe4145845908ed00b604580a501fa03dc3c3802d0342071e0b5883c805b022c05280a901ee088403083f501da178433e802d103a071c41f83fb08fa123429081dd8a0621020e3c08b014a03dc016881d09be03b4054822102d620f42f086090cfa0a041f881c70a2611f42488839073e0772016c0ed0116029405482210bb2164426f8079005a026a0eec07b065d071e0458221014a018407b80f905020a2c2908841031a140c2408427103a013c1fb416b87f20a2c1ac40cd8136032605e8068815303dc29d8539107a093c41f402d81ee022c052828107f20fc4145802d0a7614dc41e8339108100b604580f7014a1b7c16484df01fa1e1c05480050c0a01e411080ed01f217842ec82710c1216440b58097019a112c01680a3853220e2016c0cd059203f407b83f907e20e7c05180c9004a00b4175891b0f5e0cac497833f01dd022e26f828701fa03dc07680f905020fc414587c10f02091c045880b0a2611f40ee848d09161f8c401821d03e601f41af88f5043e1f341278807034217642c885cd0136071c00381030ae1087e004819d0f42026a0eec0f90516) (ReplayFast.packedGroup 6 0xa1c44d80c3011605d620584da818703f43c58311008a217c013819908fa0a1c140848110fe07540818bb8808b11f407e878b07ea0a1c1408175017e01140ce81a1109a22b4309808b09022f8443f404582ea02fc1d280fd0f1603dc414802508460fa41fc8073115a10f444d83110052030c2af85f700ca0b6c01f8043008a0af443788a108b60c1a061c0fd0f1600940ba80bf00e622b421e889b005203ec3d18287050216843d4887f03aa05a448a40738a6e03f43c580fb0f4603dc4148957004a108c1fa828701da01cc189808b09b60df41ff86450c96193406f80c307f621320bac437004905b60128229045a217c21b88b082d70684189884a826303dc07c8807014a20f2070c0e101c9030e00481f700d2030c2f040e587ea0a1c20584d881c30fe414584d101bb105423c40c187d209e420a852e8117255c04588ae817f255c07b80f904f5022e07b80f9096901864ab80f701f2222440f80a70fc901460d0846c809f145c25640318a96113a016c02d09c61384421402d858620a2012c95707ea0a1c07e80f701da03e414083f101f601840168031016602b43c8877d009e1f0c29d81a106260144012844301161f2420d82490a22147c3e386830d0e19fc1cd822317de16742ca8503051e0d8423e83ff09b61f12045c0250886014407c802d006202cc07e80f7015a1df402787c3062614ec076828107e2030404586070c9618741cd82690f8d022e0168031016602b4060802500a203e407e80f70efa013c3e18313034214ec07d879100c20fd414380ed05020fc414583ff0116127c2918511134a1f1c1cd8223084e176c2ee861d07ee2fbc5df850308fa136c3e281fb080207d413887ad0f66090c08587b503d2053a045c3e904f20392012c05101f200b401880b301fa03dc056877d009e1f0c18981a10a7603ec3c8806105020fc404585130f8e0e6c11180250f9213bc12489a5084a1ee405f835f05321ef205fc0f701f603e43c883f501da16542ef867f03e207ec28e87b50f8a127c408402581f200b401880b301ee02b405f87b307e20a0428987c704460e6c02880fd0efa013c3e18313034214ec07d879100c20fa407683f9051609e429780c10bb6185420f8bef0abe141421284270f720fdc175816d004a042c03480090f5902fe01880f7005a02cc05680f907e20a0428987c704460e6c02880fd0efa013c3e18313034214ec07d879107d203b413c81f3017e14c424f80c10bba177c5df824303ea1ed41ac87c4818303e407b80fb0f220d6c1b087bf01521f1205fc02d006202cc07b80fb01f202b43c881f307e20a0428987c704460e6c02880fd0efa013c3e18313034214ec36180b500c20b2407687c909de09244d289a9135609c42ef8425088a12142e9835b0cea0ea41c3408b80a203e40168031016603f407b80ad0efa013c3e18313034214ec07d879100c203b423e808b0f8e0e6c11185030cf618741af835b06c21ef43df87c5091e02a43d987c903e60f7a045c47d00a203e40168031016603f407b80ad0efa013c3e183130a7603ec3c880ed0116123424887c50f7a07ec1b083970bba2efc26783ff0425022e1f882810a22014407c802d006202cc07e80f7015a1df402787c3034214ec07d879100c203b41fc828b04f21ecc10e81f305a61f24124841f04e2178406f868b0a3e111c3d8818b007e033c01282eb02e21ee401583f680a300b407c80f707d209e41de837b06f21f2405f8031005a02cc05680f701f20ef43e483bb08ba1eea027c02d006202b405980f701f20fe41458477009e0ef41dd87c908ae1eea027c02d006202cc05680dd011603dc07c83f9051611dc06087c704460e6c29b806101da187433d85c10a0611f407b80f907f20a2c23b8bcb01821f1c1ff80fd0efa03ec3c882870502013c0b587c50f5a1204004819d01c201443d940dd81ee03ec07c879106c2013c3e2408b806203dc01680b3015a03e41fc828b08ee03043e382230a6e110c07e877d01f61e4403080ed07b20c343dd808b08b6013c3e487b10f8a09240ca81fb10a100c607b8031005a03e43db80ab01b71b6c06ac2c90aa903362cb855d019902fe297841f1321022e1fc828b08ae11da027c3f90516102c5e54031805a08ac07e80f701da03e414083f1014e0efc3bf804f0f9214d405f87f5062600c4288851308fa107c04585a9091612343f787e1072e0d7c03e85db12662eec1c0832c811703e401680a7017e1fd41df80f7009e1f2429a83f1050200c4289847d045607ec1b0808b01aa084a045c0fd01f21dfc3fa831301da0ffc26786670c3a0e641cb87eb05321fba018c0d501fa03e401680a70efe02fc3fa8313034203dc02787c90a6a022c1df822b00c203b401884ef073626944d484671342036c2d481fb06c2177c30e84fd0cce133a06dc0fd01f21dfc15c890d001210443e540d581fa03e401680a70efe02fc3fa8313034203dc02787c90a6a022c1df822b00c20fd414380ed05020fc4221851f0d0e1a242ce828f07fe106c2888031073618741b085a909b611f43418bef0d1203b407c839b0a061874113835f0fc2123c3f740bf81ee03e402787c90a6a022c01680a7077e08ac03083f9051611dc5e5844307fe030428f803109de1a14344868b073626945df80bf081616a205fc0fd01f21dfc07681fb06c2)))) (q (q (q (ReplayFast.packedGroup 6 0x14cc12842678ac21252132c13904bb048c0dc811084a72bfc4b9824e807b126401e849484a317b43a881370336048c08881a304b611cc0c9424f90a604e408886f1021d093627888128413126c249820908a109261938498848f098c23185b0848b2e6432f40cb8466032a114c2291595020604a80808487008c597422d80462caa115c34b05fe0aa2114c0231565089e0358036833b03fc52d4185860206142b68227033a015a113c301030a15b400980568173166c05c42258c6218a2111c6030cb508865d98ba4843f0d0405140b3804602ca10ec3291749085607f8213867e0a4c1fe85bb0c0603f407782bf0aa907f62d1803483f70a4c5c680f083ef16ec07841f5803627ca0f9c3d301cd07c607885510df1077619486f8821b055408641c785ee2ad20d0c293115506760d8818c83330a4c433419783d206ea0b6c33f02da03c20cac12b0ff50636090812503fe055a0bdc12b02bd05d62f282a082db1544077415d838a0ca40ae416b8ca2057a0aec0810afe057a0a9c12b025e273a0a8c1a70325050e0f484ba826304bc2bc40fd867e0a9207dc217071d03e6055808281ef098407340f1867e0a8a076c1df024903961b9809e80730f8c1f5834e806b00d401c83b517a103860118a1e81bf06bc0da803881bb082426d40db8c56122206ac5eb054503360a181228193094c06040c584662f42061c0950b15030612a8124817f04fc09140b584c614ba059c381058902be10684da815b008c002408b81161322054c37f102d029e1f2838c81470a5c33a409b8556150204cc0ff1735025e07f855281170a4c42e407b83fe07f2039c2930c7901a60a9828502a101961b0874680c70974438406186da21b202cc37107f501461078350809b0edc184404790b60cf43354045839a06fa01ec23f075e1442016c39307c60e42014c329102d009e1a282a2804b255c0128027015a02cc05a80f701f21b0c06a4027804a255c01380a7015603dc06d4027804a255c07b80f90f6e1b1c05880d4804b03e401287f312ae03dc3e082c9015e1b342a980f9004a1b3416483fc804b255c0128423059203f407b804509be02943c386df008e01840168265042a091402c808b06c2009c05f8521031a19dc33c867d0b22157c014809b019a026405e830d009a018a014c957008a029407b80fd0f0e137c0238061005a00942118215004e148405f818d0cf21674122881b048620840038009102a1d341ff840f0c8a04c2013c957008a137c052804700c200b402c808b06c203dc07c82490f92091440d8243104203f43c38221004a108c1f480ed07f200f40988313004e0fdc21f883300520e8c028864b01be17e430e806505b60bcc01f82bd106e118c183405181fa03dc3c38313051609e423880510802110c40a8067823a061a013c313004e05742e38bbd01be190c0348471000e00241ff874d102900f607b80fd0f0e03e421c843b106600f4014891480c303f407b8957008a02943c3802501f214ec29b8131108210e421d8833007a00a4478404781fa03dc4ab8045014a1e1c01280f9033206841fb8433026100b607b8957008a029411084df01da03e414083f1005a0f5c1ed835b06be0d8441d8839011602a40ee87c90bc2032426e84e50916143a016c0f712ae011405284df004a108c07c802d03e207ec0f98821011620741ac87c9008e02fc29084e5031a19ec338867f00c20f0441d84b301ca065c098406181fa03dc4ab8045014a1e1c076861d06261474098849f01c9011e012828107e21234061402d81fa03dc4ab8045014a1e1c11084df01da03e42ab85e1178e17dc2ce867d00c2019c039802d0bbe0e8c1cf80a3089500b64ab8045014a03dc40a80fd0f0e0884012842307f20a2c1ea807b08da04c42078479012e02fc282802d08ae11640238836812f03f407b8957008a02943c38025084603e421d843907ee20cc01382dc80f700fc07b8957008a029401283e907f2110c17c883708320c1a039c0ed008a08845e380610bc219f42ab859d0abe03f407b8957014a1e1c012842307d203e413c80c500ca0f54013802907ee112c21f843d017e04c4282805109ba00b4221852e80c303f407b8957008a02943c38221004a108c07c83110626112c098843d07ee009c1f9404592ae009407e80f701da03e41fc828b01f620a43d1878b02da01140308073011614e41b0841701821f241288097115a01ec1ff80dc818b155c2ef855f018a019203dc5390846187c26788b10cd210ec2f0819910bd01ce030804502da03f43c58957004a108c1fa828701da0df403988fd09b60ffc0b5840b115901ce4ab837d00c201140b680fd0f1603ec3d180f71052009421180ed01f2105c06087c90a6a01cc45681a1012e17841ed835f0cfa2294283848b116101ce070802480c301140b680fd0f1603ec3d180f71052255c012842301da03e413781f103f607cc030808b10fe0d643e483c700e6123424780bf114a0e941af807b0a0e03c433d80270052187442f844b062610f4456407381f61e8c0fd808b03ee2134136802507ea0a1c14083f10c26105c456850f00e602fa022c02505020fc423e80451162030e20b850e808b0114045847f114a0a64061404588fa03f43c5804510be066403988ad07ea0a1c0ba40c388fa03f43c5804510be066403988ad07ea) (ReplayFast.packedGroup 6 0x24c068832700160cd41f183ed013e029409b8197023e0d34131835f152e07c459140a58592093c15d409f8126027c1d683af04ee002c09282af0562048c1318183040e042c13386110882170c1cd409f801603240df409380160b2404983a7037d024e00580638592073402ec1930266043c008811e801700cc06881d703be07a4031800b152e01740528a95151e0ca40ce84c3067a1d5454482b1179a02841d886b70d9e01e40dc872480bb03a403181e503be0b2402e400b81d2018c0f281df0592002c02ec1d1092a005e088811302661582005c06303d2077c01980d100160d0419f8b5116460ca415880a113ba025435b86ab179a0ebc35d848103721a92005c0e903ca077c0eb803301a20b24005813700ba0ca419085fd0b0e023c04980170bda06b40cd405d801602945a280e903ca077c16485ed013e064a005c0a501d2018c0f481df03ae00cc16480a102722d144ed80950d6e023c2c285650af2002c093840100ba04842e581a90a8504e601980d106520c842fe8587011e02544ee819d13a9029607480630272104c052811081d303fc0748ae303d22bac0688a850682077c01982b505720abc5d689c906a6025435740e981fe075c0f48aeb01a22a141a0819d01d22ba20cec03301a20ca411240e983d203fc57580d1150a0d040eb803301d20c9c19085fd0b0e023c04a89c9056207c456e40e9859207940ef80630932073c0c9849303d203fc57580d1150a0d040eb803305360b441d9809f1392028404a86af011e0d4c07485890b0a0d9c3108617086a2b9c1268ae4813f018c0f481df02760ac415b8353013e1d743778017080206d43ad406383d2077c0eb803301a203fc260806315d62a141a084ab0cb61634047809513920ae432c406383d207940ef82c900c607440ce8139026613640c9836d093608fc089419d901e018e0f481df00c502960f281df05920734052406386e2135a019c10114ba00cc0ce806303a209940a8c37101b900ce0ce8063039a07240808a5d059206f4532803307260b240ce8063039206f45328033020229740e68261024a293c52681d104c606041338a1906e629b2019c19d00c6074453581cd0392040452e80d1059207940f48193149a29b4099834109861d74019812102a2069c1ce89b4837b0674080826514b9029641a819280c70f1c1e18a6d077e040452e819d01a20b245268a4f049e0d045328111022604cc1e481bd03ca24ac11e823f092a29ac261875d0e7a1b3c03180a50dc50f260df819d077e040452e82c901920e9a1e3c3bf020229740ce82c903d206fc1e2c12504aa0e9a1e1c3bf020229740ce82c9049e19621dfc10114ba06741dec1df073f04d4091435f86be0e7a1dbcae309862baa130c391024a09840c943b58642088c25543a983a212621d3c111074b14f408943a38d4e1adc25186be8743120435b439f8eba1cac2518760873b1adc34b80090de90e6e4eb8b4116922a445a3857b14cd0e660f483908727064c1c8c123034a04921b3c17f024206cc385425386e62a72068c0ff02022bfc57080d10392094c0728151826e07340e482c9002e06ec0a8812084a703fc57080d114c607340e881c902022bfc16489d3151a028404a8253026604e40c9839303ca099c1b0c2630249099e25c835906ce0372129c9d301fe2b840688a63151a02540e480a103a2040457f826703d2094c1c942678202048c57f40d181fe2b840808aff04ce04d409b8a8d14c603444e980a1012a1a92135c08506c1034606881c101fe2b840808aff14c609ac09c8135026e274c54680a1012a044c1c981e907210e4e59a8b3b167a135426186b684d70704133c0ff02222b82068c0ff15c2040457f81c104d6274c5468a63012a0b24068811103a6093c089813301421aac198839103ca07a444f826687230b240df80c10a790346531807d00fe0c9c07f8ae10726034459d884f04830edc1208bd081a301f403f839307220144193847d090a034435d4391864e07041c8847d090612143b980d1876e090414d851305d203421c9c32703821a7c02886cf09060e4624c8b3a86c70d8c1d78282870b0ec422942c1870a2af41608b56870b0e445ae8385157d0e461c0837f15910e1e0d3818a82a3096c0a8437d87c603121bdc3b106690da6100836886f30a5c2a9436986d22eb21bbc377154e2a8c1bf8aa086ef2bcc1c2838315e10dce06983618db21b8c25186e486bf163c25084a50e650d660f484be814f0e9c053833486af06cc09041f380a607cc02b435187622f421a2c6af0e56021436e41a984b606a40c94339874e0d8c1e48282865b0a542644323852a0ff2056c295015908b61498882845308b4114431385120a6a186c1010c71038601080e08617006451a4309836611ea183c1ab047e05c2180c31d10c90be60a6811085e70bf4154424d88ce093420142dd89820e2216dc1eb03020492169c125097212ec05ac3cd01690b160d9847685870cfc1bf82ef0b550b061c18b588293074440781130292058410c81e708dd0afe00e89f080eb06c403a42a5879a14a2148c3810c0a17cc1918576851f0404543428b8ace15e2143c095011d0a1630184a884f7049c2bc427187021ffc059420384061142126c24d085909be1e6852e8173007c06980b90a9d09b65cd8627009d09a61d8829084a3)) (q (ReplayFast.packedGroup 6 0x67e16385450171067600585ae800300041bc419b800209b2045c001011502a600080a88333000410f413980020cb209bc00105a9047e00083228217000410941018002219a07fc001034103ee000819881d300040fd40ad800202b2014c0010051039e000835481cb00042aa40dd80020bd206bc001102d0346000849c819b000418740a38002028a062c0010a8d02e60008b94816f0004264409f80022e6a049c0010c4501e600083fc80bb0004312400580020012028c0010a9900ce00080b88017154c000c10101fe002c56d800100f6040400580d100a22c1c019832700f2011c57d4033801604040288b0701fe2b6c01980d101262bec1578b010cb20ea4582832900b9024e00081d7020203fc0058adb0066034419e82a30bce2e7c313888b09562c1426083a880a301440058001051e079c08080ff15b600cc06882c90222044c0d5816102c624b44fb889d047e2aa405e86c50da201e457d833f0d9612cc367849509022c1203cc1010016014407f8adb0222024c089405183720006080800b0066034402884c1013e2bec0008b05065202dc03c86530c06077414740b78016040407f8adb0222000402c80508003002c080809f15f6014407f8adb01a20b2400081d108de0844147880f02262aa419f820d0a7a095c12a821916120e0c42a85ab01a60bb402d8a24814f06ac0aa409f80a2040407f800b15b6029c0e8809f101d029e028810101fe002c56d837100b20abc06e8110813f044c10680938356024a03cc10101fe002c56d81c103a2121c582405180a201e404f84bb09720d24053821101a200cc0058101160a0ca419b83210bf615f42ff866f051e145415884ed139a0274584809501020e8427340a781a200cc005810100f22c141948051013e12ec19b83210bf615f414781bf0382020415889cc813f002c0808afb01a200cc005810100f22c14194805109760cdc336407980a2040407f800b15b607442378495046a018e25c84ed04b2086a02ec4c30ea9014608080ff00162b6c0198051039218fc4e6805d012a0a3a02ec00b02022c1c07f8adb00a20724088820b02962c0402e827507460f3443a405d80160344031810101fe002c56d80330eba1c8435784c300fa01e458287530d9611bc19980c480a3040407f800b15b62c1c01980d100ba0744582805115f6023619e808c80a30abc028405d820203fc0058adb0222044c0d5805d01270ac4157815480bb040407f800b15b62c1c164805d00a10236445862f0bf901760df83a705f20a3c1a982570142027a028c00b02022c1c01980d116020144582832909861d5402e81c10f06194c301832100c70d04147405d8e5e040407f800b15b60b240df83a7051e21ac12b825904d61ada028c10101fe002c56d8b070592074423783a9101e044c1d3886b051e06ac12b809f02aa0ac41a9400b8592002c02e8051073e07441e2846e80a3002c0288391024602340318411033d018e046806300160e4409282c901fe024c0c9826104c6060425c8a2104a62baa049c05d00160e3c0e7823509290236005812300ba09d413e81cb1032083410d84eb0929014607f806300a203441a9805d001602341e684b909a22b8c2608add01e2178c091861707110236028808586ca0d3a031c0ff1509014607f8a8500ba002c06882c901fe014456e812505520e44091806306822bac25d8359041a098c231819301f616c2031c03301fe014456e800b02460054357809505622722028c05d0066034407f833f00c6072c04289c9012a1abc028809d06621262042c00b017e018e068833f00c60394357406380161cac01980850dba018c0df872104ae01e4073837d0d95018e02e800b0592073c130405d811a018c07f805d150a2ba40058033017e048c4e4820d0282082c04a86b709760eda046c06301fe01745428ae9001600cc05f89c9012a02345758123041a050410586b709862b8a046c33701fe017454280d100662ba419483210bfa161c0058063017e272404a808f011a092c2fd857d0102070c0e0854b03de09f413a896312be040424f81bf03b62a7410d85cf0ba2035c26e841b024a0a342ea868515ce05dc57184690a3a113a031c0ff00ba03440198ae90652018c0e081d5047208dc0498337064217ec2be8a9d173a27cc01d82d105c609c456f409381fe0174005809315d6029425d409380c6070407280ff00ba2a14068803315d20ca4005834106421abc2fd80950c3227243c180cd15c5018e07280ff00ba2a1400582c9014e018c0c98bb10125029e0058390812703fc57680d100662ba41948a9d0e820e0c2ff85990126029c1d5813680c703fc02e8a850016018c0df40938066000439686b10e46021403c80b680c703fc54e80d100662ba419480010422085c1198aed026e0e0c05386b104420214396405d80160e7c08581cd0592093c031805d00160d82031c00b073e00cc09c80a101a2024c074810b00c60ca4133811e8273002c0dd4063801606ec3aa800b073e028435580630272065e1b084b880c7002c1cf80628273002c394813909460d843ac413980662a5c04a89dc826f00cc355871f00f21b2208fc03316a22a544ed80950745042e0058123073e06fc06482c9074903a600580a580b2048a049c00b077a024c1b685c509b5024e1b58092813f03441a083448127) (ReplayFast.packedGroup 6 0x2a6c2328373012a1d3435c86c109461aa2110c295052e2d7c057837105262d5c184820504160ac44f0836516ce088454d8373049f1264182849284430a6c1d98493108e1962102c297052a2d9c1b88b6106f208145b4420b852a0a5c0578b6716be0dc45b0837916d22d9437f84f309861dd4422850a840b2d8c15284670a2e1dc2057c29505260a5c5ab82b1052a0a5c0578b5f024e278414a829705262d5c54d834b0556089413b829b029f0ecc24984c1081218cc2b4857914e102be1b88379052a0a4c14b8b5704160aac05783571092053a057c29505260a5c5ab82ab04ee0d24057837116c20de45b48b6509e608143b58775076614343a2823f08521c22102c29505260a5c5ab82ab04ee0dc41bc834b04162d845b48b6509e62a6c5af8993131e13141be82a7056202844f08205064e093a102c39510620a5c3b787570e9e1c9c35e846b040a0254386832b08522eec3a485db04420eec3b4437d852a0a5c1b88b6106f22da42798483052a0a4c14b8b5715360d2c15880a113c2093e1be86ad049e1af2105c295052e2d845b48b6509e62a6c1498b5704fa082c28686bd056227841bec09514e10d5e5e586a106ad0de614b82950677107c593427786960cea03bcb7316f2119c5b6405580aa01dc448827711010aee17082ba86eb145c1ff84c309a61de21b9c295052e2d7c2608659113e08340918b0d03b20f2a1b8c41906df0a5414b8b26843b0a4c10e41c5864e070403f807d0932126c1f386630f25046e1a081c50652046c3f4436d84c60bdc4594367945a04045574309881e0c221b1c15b13fd0d160ec88870b6e12b20c7c9ed068a2882099c133026a064a0c2c2af030901ae035818e86c314ec29b853911d10ba62848494850306ac14040318a2e00c216bc29506c109a619e82630c0605ca130c3ef0d660aa20cec19d0fad02161748084836309dc0d842599396288c23389f500e2017c34a80e480e70bbc039425385c62e9c12982cf05620dac15582fd05f609a40fd4253859a094a12bc2ad04c2026c0fd8bc9059d076e0ed80a083e7048c09380cc836306c40f941db84161a4a08fc295023d04e60ed8138823f025c08f421d852e2c620b5c16b043903de16b819e81570ca4051408380460962000c1c502be16bc2c086030652087404180ab0001014e03580f704ae014a148c0ad05210d86010800a86ab125424d836d113d0cb60be831502c502e600f80b884cf07a4133431f8526027a05dc32901750816102832c81170a4c04542e989760f3425c416985d205a43b6841706a901d618f801300e90d7e382812086ab043c14d81f90882105411e4353832605840a3810e859304b416482a2869f0c7c038417f82fe224a1a6c15b0fad0d160ad8a3086770d240fd4339844a124a19ac49b064e028a198caab067a2aba196c1ab178906be0d78478826f0a5c09b4323803627ba190c38101b90c560f581e30325072e0e581cf032502ee05d85ee833f008c0cf425b9166098a07bc06b03e5019e0d2825b00cd015e14980e480ab015407b8056829f06cc0a74027804e16ec131420f86ea083c26c4313876610d4288430f97121f3a15dc2df03f509b614b809281fb0a5c07e4263852601e20e1c01b038508be11780c90722098a135c2bb0f05098e2398192830f0aac0fd417f862a0c7c02a402585e200920b1c2db0722064a008c01102c6098c1de817f032608c413681128023004413183bd030e14bc137852b07ca07a40a185c509b60744089418782c6098c0c3801104d5058e13183bd0022058c0e6819304d706940874163837e0474447413f803204fa008c263077a068c0c9816302c2191c00881bf023a172a0c3c21703260ef40c3425385520aac13540f381e6094a0d6c297035a1d02098cab314ce04c45a38b3700520e041c18b2b083e2d2a098cb371566299c5488327061e2c741578b4106262d2c3a085fd0ace0c8457282b10262275a190ca671522203c09382b10af2275a189c1bb083e2caa187c1ef15210bd614c846085ab130c43b805c80df06c403742c98ad6003a163c2ef1166047a15dc61901250ade139827f03150a3e5e781a304e6062a144c023003627f2141c023052a2172140c20d032508f60d9840f0c21063e0c7823d006d09e656e8b1d02b627ea138cb1b163a119c58f426d845e09540c940c181820842135cba7049616b20d0c2930342216a130c34b0551096614a80e484a70d6c2ed413f817a02e2018c4670062017209dc13b027e064a012c37f01a1005e0128016849f00941b141a9804a06a2125c025067108e601283a6846f009443e4233804a09820a4c025029108960128862844300943404161804a05820b1c02502c5087e0128288842700941894211804a14f204dc025013500460128010840300945e941fb804a0a0a0c9c0250325076e0108004833f0e04028403384022eb2012c95712e6076c20f83e907e20e2c3d5896f052e0e040cf87fd052e25040128211070200cc48f40fd834203f20f7c32703e1076e14082790436076a069c341022d02e6069836f0171076e01283e907e20e320cfc2ed033d070e19f8116837b125c05b41bb8702035a0dac01b0015045e14b8116835b2e7c04f41a19712017208bc1a101dd035614980d48097012c19d8116834f006c00041a1800a181206ac00501a9))) (q (q (ReplayFast.packedGroup 6 0x10640254003852e107c52480090556107401f800313d6094c50b807100be1a3c0c48123024e02bc15482ed0add002612982b1083e0a5c00489eb14920aac01f8a1700e2017c3478033023a00aa019c2b1083e0a5c00489eb1492285c02f82ab00e21a341578b6f025a04bc58a825d15f1002602a841f083a00cc155825304c201c4004811d04ba026c1b88899055e01bc101808680df0a5c03786950d3a1a3403b851716d604bc57b409b823a0974130829705520abc15684ff113e021c03786910d321a5434e868d080212845b64087852e021c4f186fb0ee210043bc406f852e026c02f8a41041201bc511409b852e28545098a0f13ea145c037c12f0df5002601982ab04a601c402a841f04c20a5c20e803f01da002438e868f055e1c4c104808700be196450a84a10e31019e037806700be27e40968a0e8013015420f8297083a00fc057825307de0da4375871d0d46021c004834f0d1d021e4f3851713d1015602a8033883a062402d803f0d1e00ac375806105620a5c157806700121a8c156803280cf273c4f1812b139501861588297083a00fc026829b021e0aac08882af031206bc03082070dd61a3c38b87190d46100400489e28057107c20e803f009a019c0ff82b10e221a3c18882af02aa01a40c881ab02060a6c08986fd03f200ac5dc871a80b7094c158834e80ab10740f5805500ea0e1c0904055855a094c0f181eb093e107c14b841d007e013402a805b015e019c15882a910ae1c44389868f01420bec2d880f506221a8c07581fb0e3a0d6c36b83950782021c29a834680b7013414b81210dda1a340c581a304161ba202ac25303c61074093825d02420adc0d482af083205bc14b8b39166e2b8459a83630861010e01f804d00860a3c02a4043809a010c02d842708561d0a02dc04d0e9210a43b740558e221c6c21287168087013438680b50e0100fe10e8371007e0ac4021403f82ee026c129803f05fa016c15883cf0556015204dc2f3007f00fc0bb812101360a5c10f404381be00fc157809b052a0a5c0218b5f13c206dc379406f944e26c40968a4080870a5414b8b5f08ce2d8201fc03f0832026c221822102ee049405782a9007e010c157804d05e6107c1ac806f047d036614b8a11148629cc06c8acc8087097c20f85b0807f02bc1108177024a0aa404d8443007e0bfc021825f03d214c2021c295052e0ac44f0817701be026c00a8a71040a025454d403f815e0aa442b82ad007e0a5414b8a3a807f026c221803f0a7e01d40b38201045e111c34e80430dcd08be06f869500861b82110c0af01360a5c1b782f3043d037e04d8443047a026c22180df055e0dc4263421f95fe05e451640df852a0a4c58b804d0136110c18e821f0832131c18084770572043c06f829705262c2c5ad8a0d13be2bbc0ad81290dd1087e0bb81210136110c11e409b81360dba105c02b13fd026e14b841d167101361b7804d01360aa410e4209948a292428b8a4681b302f414a82970d861b5436686d301b20c92102c6b50d82111c351409b813608720a7c517029e1d8c252873481370bec04d4153852e2dc44f38b7714260884522404b85da000c14b831702a629045078b6b161e278c57a817900be04a4025415380d201c4104829700e201a40a989e514862c441028a1084130a5c4f38b1314262914102c05f025a1a320a9c003052e096423381530de5053e3bc875f094e1cc2026c2df04960a5c1498b1905320ac41b280af06f20dc414a8297009a0d2c13b82bb076627845af8b6916c22a6c0db86f7029e13cc5b241b7825e04b4578825d1619013614b8b3506e206dc20e836505760f3c1e682e1043e0de40268209052e2ce459f8b3d06ea2cea026c297009a144411a820484130a64104420596722cfc59e85a5155d06de0db829906f20dc414a829705d62d7c5b48b6116ce0ecc10282090dfd081614a82970926082c5b241b785320ac41b2837906e20a5414b82e305ce27845af8b67036e2a6c1b98205063609fc2888492840b0dc41278204836f0a5c14a8b6706e22d841bc8b6916be142c5b286ff041502d62128706815f02bc10e8253015e0a5c10e841d06f20dc405a8b3716722cfc117821305560b14153824b166a119c3b281b709c605643b7811304760c4c167424b855e0872117c29706e22cdc10e80af02de2b841b18297083a2ce459b823d055e10c459a41b78e0e1d9418384e30edd02d614b8379167e087415380af052e107459c8371166e06dc0b78ae106c61c0c05a823d0e0d02d61bc844508921c3c05a86fc836f02bc14b821d083a2ce41bc837105560b140db81ab02e20c14139873b0e6e09bc222873e836f02bc10e82ab04260a5c546841d1672049c1bc833702260b3c1708277054a2cf428b83450e7e2bfc0db822e8427084c155824a860b06ac324406f80de0a5c20e823d060a145c184406f852e107411e8a4700ee094c50a82b100de27a2184c29716de119c12982b1052e285c52489eb00df01bc02f8694860b2dcc28b8b74847f0a5c20e823d0e961dc411f8a4305622794129806f1422017c34e423f88521094387877b047e2114288410597320412110c4f300be1a6a105c4f309861dd2057c297052a0a4c5ab82af052a0a4c14b8b5706e22d7c0578b6706ca0a9c15582b1061227841058205044208945388015079a) (ReplayFast.packedGroup 6 0x2b7a026c41f0099013e0ec8341009e05ca026cae1026a04a415e800f06ee008c0264129826a2b7c54e82530251054e17e82b104a605fa027c223009d053e1af81b30c21050e15686610456061a09fc02f05a504f60f78ba682730e0c0b640fd85ee03f209acadd15c201bc542412983ea00aa090cb9904d9046e04e802a81b305f406c812080870a9402182a8822f00644f84103803200aa05ac0b50125040600f8a2a80670e44019812281eb144c27740a78222029c08940d9834a06c204ec023057d001e081841f001e001c034c083164d0076011801c800f001c20f805181be003a00ec0d70f4a0142003c0d90256107c0038a8b08362cb420b8b2b0bca03c2003c41f01b2298400e8115151603d40038069025602540038b170836105c5968b2b098e0ab4233809d0f3d03d620f8b170562274206fc19f0f4a06ea06cc01d083e2ca200ec0d9083e007406e800e81b30abc00e8083155503460118a76803b107c593801d083e0ae40078a61165e03644e8401d883e2c9c15c80d1083e037c26882b3003a0cdc15185e314c227442b281290af22a2a06fc9d10252298459880611515034620f80d081bb008c02b40d982520002068c2af162d033e07a888681870b443ec40a9803600aa052c01b003e27b204cc1d701ea046201fc217032500be0f480a4804b1344169400f955a003c012809914ee021c5558abb03d22abc017833f0bd2038401f855a81332ab4012800f155e29dc20d8087156a04d45554087855e021a012caad155e0094557809915722a7453b8ab7149e046c1578ab081332abc55c800f0562293c53b8a9d0132075c0918391055e055c0cc8473041a092204cc3411376030c04c409b82fa04f2026c04d01a1025e04b807881130dfc06e406589a2075202cc073156900b6327805c801f003c554401d896e14942748338801f003c5578101155a00740168139155900be08b8a76805b2a7c1bb831f173e03bc19f8a74803b105c20d8ab1153a2acc0a78ab4801f0ac40178aaf02022ab4034801d153a2ac4007802d00fe2e6406f8055173e01fc5cc812b013604fc06c84a902160224528815d158900b620b89bb083600b4559400f801e26f408589b6805b053c5618a5500b229f200ecaad153a2ac40958153005a007403f8b9901be03640a18a4e803b04ac156809d001e271c4d9837f04da02a43ce8b990eed003e23e812b093e017403c802b0ace186c16b801d001e0034203840900ca1e340674153956204ac20b841b1566017400a856714fa29542bc89c0809705e4025405b83ae016a0a7c12b15560bbc0ba41438516017209fcac914b22a0c0ee8ad682032ab40808aae82732aac10a8a76826b0bbc07e411795762aac1618ab482030abc012ca7702162aaa010c021004903d600585b88007000c13540f380060d9a076c003033900c6001803081d7000c0f940e7800604e2072c00305a90336001813e8173000c05c40c5800606d205bc003033502d600181008133000c04c40978006025a04fc0030189024e00180b680ff000c0494079800601e202ec00300b900160018004805f2aa400180b5005e2b64552807f15aa027c569812b0199027e5568acf01ca0dfc094816b14ad01fe0018aad15b22b3c016837f013e2b4c52b812b015202dc1938497020e070403f807d0932126c10782410f2d039615c89c4813f0abc563810b150100be00180b5155e2a7455680e5005e039c05b809f092e15645cf80eb0256221c06c40eb94a62b044458ad081cf000c54e80e5155a02d4557802f01ce02dc24b82b101bd039e0018a9d01ca2ab405a8aaf005e02dc04d849703b20362017c02f0342000c02e8b81158204ac4438a78805f000c02e8b81056201a401789bf0256221c4db402f800602dc24b805d170204a404d87d7110e041c52581d702b22a0c0e080a9037e0c9c0e2807f00fa126414d81fd005e0f9c3c940e580062abc54e80b5155a0abc04f8b9f01ca039c254833d057226f2073c1a115910396001805d170204a444381a114f1037e4df89c302f626ca06cca7b14fe05ec52540b5816a2ae2066c0b7092e057c52b40b5816a2a740018ab100ba04ac5c0888714ed02d655c8aad055e106c001805d06622aac1878ab4815f0cf414282628017000c00540a183b2016a04dc12900b5021e0f4812307320ac40ab827d08e602161068063037d01de26881e9010a050a038c315032e064a037c1f704c5019e00180e709e60b443c7848880b30cfc02c4061868207641438601110d017e00181bd0699016e001830280b3025416440558006027a026c657022d012e001834280870f44294403f943e0bc4556402b8006039200ac0cd0007000c1b7400984622eaa001c293052e2c6400182fd009a0bcc10982ce8007016c0018009015e0aa2004c2b100120a5c20e803f024601840c4868f0dd6094c157806680070ac4004841d055e00ac00a81250722000c019c15704ea225a001c04d05560bec1538015055a07ec20f8009024a091c157841d0e0a0ac4015825300060a6c1668135083208941d783b1056e08cc02c81530086053c06c4015854e00ac12982fb009a0aac20e803f052a0a6c1668189047a08dc11283af0e2a1c44347871308320e5400a805906c2010c1dc831105b21a8c2fa80f2805700240918061055e0ac4155841d04a6)) (q (ReplayFast.packedGroup 6 0x1bc194804a8123024404dc021083200840af809b16722cfc59b8b3b00f215a45318ba705c600bc1938bcd145a01f41d881c1044e2a34088827b13a5026e20e802080f7044c08881ab110a0abc13e815480cb0b2c5e480c680272e9c1c28013053d014e0e4863e806707240a58110804304540108033004a2c6458b80df155500ce0198b2f14c22c9c599802907062ab2019c053011200cc1bf80df00522ada02bc0291641014e0498283155d009615782b103a2029c13a807b00ca11ba010c057011e009401f880f03a205a4089803d0136203c0e88169022600f410681650502053432c81e708de0954029806f1532008450d409b841a045404bc411014d0096047802514c22cbc04ac0ab067e2a2a012c08f004a02460378a4c804b023c0858a95004a2a62047cb2701062aba02bc03100ad022606f8a4e810f2ac40018ab880cb086c13e821b039a019201ac161006a064a03ec4f301b6015203bc2ef045900665058019147101c61858a06805b0bf40164061964e29845458061165101ae20e8a6880cf00c4015406584fe08c408640519532012e3a08a76809310745494043885e101427884c10929010611582ad030d00fe0378a8a8067037c55d403185120274556402f80aa012c31581270222043c0e0815900cd007e00f8040805b0aac12b401f803e045a006c02302010006000800c804b0dfc014400d801a013200ec41701e900360068a2d00d600aa006c01d001a00b415c802503d20e6405f81250246060c09d845f06b216d419b838f039608d419a4025883a00bc20d8025001d00be20e802e805b00b400e402f812603ec007402d805a07a41cc81250246062c093825500e206fa016c05100f216ec42d806f1439009606f8a3d04d228fa006c01d053a009420e802d005e0034515810b1435003607389d115162ca419f800d01a900b600e8025083a00b45158a37083602bc51c402d803a009420e841b03422cc40108b54804b0074012802d00de286a016c065005a0db4549402d867e035407e8b43001a2762012c01d004a28dc1b68b4e804b068400ec0251452009400e841d012e0384515401d855e0094018802b056228b450d801d03ae021c0168419146e0d0402e80550b0e2e7c04880ef0162003a016c1d7010e00b41298420805b063c0528a37068201fc02e8055014602cc0168b990b0e2e7c1ae81090122023c077848301c601f41cb85a717760cba018c2af145a021c20b8a33145e28c451b8a1b06820174075858703ae0ac401f8a18805f01dc0f4812508be00bc25c4025804a107404a402580862c64021809b009200c4019809b03d2009409f403380862c640218033151101c60e08121020d00ce0198ba7064e032a018c0310086026c58c826d0c2e2c6c0f4812305ba0b4a018c031008602b2024cb25163e022458b40318086026c5918b25083201742a5802b163e09c458d8b1d0a2e1134024803080870254157804280cb07a41468399024a225c15b80c900e201940df40438136021c021814f0832094c05a8b3f167205bc59a8b37167a057428b846710d102d6043841904a602d44f782b1151e2a44136815b048a26e205ac2b1003a075c01580191416281405b8a08815b2c6458b8b1f0642003a04dc41f012b02d4007406d867e05ca035c01f155d014603c80ff038e22ca020c0a5143d00fe14389ae801b01e42dd8569025e003402082a08067040c4fd401d80660492000c01d082e00fc000806b00a2061415882af166a2ce459b89d3025e2abc05686350ff500d6036803480d700fc19d801c80a32b8401fc001030a0abc158801d009a107c0ed800f01b20634148814f14c22ca44e88a8b16562cb404a812f08ce03ac08e879e8003007420d800116722c6403582c7164d000600e841b082e014409a801d14be2aac58f8b1d007e2c8c16d839903d2026c09181bf024e072c0008b20807f2a2452f834100fe066405586170c6e0c9c590829b007e0b441268b1a81870ccc17a40b3895a15cc02e405180d6003c03c86030be201bc0288a8a813707a40928123042e018c106832c807f026c0618181039600fc09181d703be02ca01fc11d028200fc0df40c3824a20340eb81e5037202ce0c9850905d2126c2608327076901ae20f801c80a302cc1c080c2803b0074028804715c22c9c5578023023d014600e8051001e2c6406e8b2680a3007420e8b19155e2a34015801b13fe0b8c03580271679007600e804700a2003c04382910706059a028c01d008e014205dc0df1665011e15582fd05e6054c12b836510b1007602380bb001e0414160801c820b011c58b80bb82d602ec1bf8047003a003a05dc04702d62ab409c8047151501460288b32808f107402380bb05c62e9c03583271512032e0cc8b228177011c0b58419026a05bc13c8419083a2aac1c189fb1512297c09b80bd01762c8c59082db073207a403b81cb08ea09c40df80cb0fa9011e20e841902d604141718ba700d60c9c0f881ad008e2a02082c13502ae0e0c09481e90246049c0828a0303862a42082c06f04da04144f7412982ae09a4094415780de29da035c39903d20b4c091820d0822058c035815682d72c940378a98825304a45914167951604dc59840b7868202da0afcaaf015227fa0aec363166d04a60378a9680c304b4030404d95c204d4026800f0522) (q (ReplayFast.packedGroup 6 0x4132800d1562002c002800100060444093800d0012039455b400380160034002800104ca001c0e081d1001e292c53d800314fd003e002800103a20704005800d04ca001c1a0800f15a2294c19487e90bf615f40408251137d003e002800103a20704005800d000e2adc52780038652000a005c00d000a00040058ab8801b001c041800d001e106401f400f800a00040058007001e01bc5268a97011a2a52007c1d1002d0036041800500020994003800d16362ca41298a01034e01e2006c083001a0014000800b04ca0ef432c8007001e2c8c52f83410156028c59083270751003e04180050002002c128825d024e003c0728a6d13ba2cc42bc82530ace006404f400f80120014000825d024e020c0058265077a19640038b51165e0d0420c800f002100260028009000100460028001168e04c41d4400f800a0004003801500aa028c5cf832702e60ea45a9841b16990036002800104ca2a3c545825d083201240938015152100160038005001a2a1c57d800f02162bf2007c00d000a2bec5548a87000e003c00d813d13ed003e002800d15f6001c0748a86801b00145548005000e003420c80df15f900360028a87001a001c0028a5d160627dc05e800f144a02e407b838315fa107c584400f800a00344fb8b03000e03dc0238afc801b094c0028afd000e037c5544007800a2bfc0008265166a002459d800b000e2cf2005c02103d20042003c00101ca049c12e4005800a2abc034841d000a2ce4009800508322cdc5468aaf0056024c03f801b092e03cc30b89ff174e0b8c129836b00462c640ca824106f60d440138b35039e1e9c59e40058026002c006800513e229dc00784191566017c03789bb05622aaa002c00d0026001c00e8031003e037c0028a61166627f43028383019a05cc5d2806d01a628ac19b8327162e2cc4316829b00820b94210401f803a037c545401d801a004c20c801d13de0c8c548815b011603b454482b113710076009800d003a1074015801b003e28140278a0900de00b44fd401d800e02a4505400d80160074007801d0026001c05d802507060074009800d05222a2a006c2af01be2ca409580a10056035c598800d064e050a012c383003a037c545816d162d00760098007174e094c193805500ba035c5cf8b8900a203c4017801c804700ec11381590fae274a010c3bd03d2048c0df80c10225005e13283bd0cb2008424a8bb1002d00462e281d104ce0044092400983a60744407826500122ec4099823905d211bc0f4865880130744089826503a6002432c8021086e1252004c1e908de00240924021807a044a00ec00b15ba001c5924013809a002e00984170015006655c801b1411002e005841f0025002e08a80130032007420d802103a20abc08981110066049c0258161043211bc0eb81190b7216ec012800b1662216c58b400b8b76002c01180d11556016455c4025964e2ce40128b3c803b00a400c801d055e00d406f8b3114c22cbc0468b16806b2ae455b8a4f066202aa014c0130032106c00e8b2716722cf403c85bb055e009658c807315190076012801300320abc00e8a61165e025458b401d80660ad400e811a804b004c00c841b16722c9c55782af004601dc58c401d803a079c1a98161039a044a00ec01d042e011200ec3530432149c25f803910f60072010c1d10f4e00a428484eb1046064c0a381108033004c08a802103a20064029880f022600940258161043211bc1aa82410cb20ea4061829900ea00da012c0190042203c09381d10226014c00980290292084401880348033010c00c8b3100c2274200cc019004200940e88115101e029c093820d07520c9c09881bb1562005455a40438042074408a880f014e09f441181e1041a018a012cb2700322ce401282b1058e2c62012c021164e2cd4557802303a2274c012812d167a033c5464035813211ba010c013022a008401a805700a6044c08881270096058410c804280af00d40108019011e017430d805b16622cb45958b2f16522744096805680b7017430d8093061a08a40118111156e2ac455a83191571015e233889480972214182827303da06fa021c05b037d00d60098021005200940298113022205840938211006202640df40298432079c0df4025822a029c088827d03c20212010c02114c20084044808e8043023c0e08021155a024c0158583048600a419480f88043023c03381c9039a0704009802b01c2008c01a8021156e079c29380ab02a20cdc25e4021956e0ca404340198836004e0108419022a0064021804b03a2044c4078021004a004c4fd80a91555010e00c81d10096203c0108043009600644078145024e07440898021002605c41838305071e213c0eb8327023216e42dd860301e20142021c11302b2049c17c8b37166a2abc009841d13fe2ce406284670c6618ec021404b8042106400c81d1022a203c089803d041a025a00cc019004201942d682ed174e0c9c04d825304b62c940d68aaa8033008420c809b009600641588b2514be015c017c383155500660258021003229ac537806b14be299c017804714310066025802100e201ec5928047003200aa038c04b00422c840238071005501ee04d804b004204541948091005201f41c181c100f62aaa048ca03163a011c0818a308097026c0378a951532024403c86030136) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20044 : (runProg 6 (evenMask 217) (s20044,get4 s20044 0) p20044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h73 h74 h85 h89 h98 h100 h114 h115 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u53 := (R u117 Z2681 117)
  have good : Claims4 f s20044 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5167,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1445 96),(R (R Z6976 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2646,Z3703⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5624,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z7305 u75 75) u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2959,Z3881⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5956,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2022,(R (R Z7572 u21 21) u85 85),Z2022,Z2022⟩,Z3180,Z4335⟩,⟨⟨Z1191,(R (R Z6480 u21 21) u85 85),Z1191,Z1191⟩,Z2313,Z3418,Z4763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5253,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1522 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u117 (R Z2731 u85 85) 117),Z3764⟩,⟨⟨(R Z616 u75 75),Z5727,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),(R Z7403 u77 77),(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,Z3005,Z4053⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6124 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7657 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3236,Z4445⟩,⟨⟨(R u32 Z1221 32),Z6670,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2362 48),Z3455,Z5001⟩⟩,⟨⟨⟨Z304,Z5305,Z304,Z304⟩,⟨(R u96 Z1561 96),(R Z7152 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2786 u114 114),Z3823⟩,⟨⟨Z678,Z5813,Z678,Z678⟩,⟨(R Z1892 u53 53),(R Z7455 u77 77),(R Z1892 u53 53),(R Z1892 u53 53)⟩,Z3052,Z4119⟩,⟨⟨Z1024,(R (R (R Z6246 u21 21) u75 75) u85 85),Z1024,Z1024⟩,⟨Z2205,(R (R Z7673 u21 21) u85 85),Z2205,Z2205⟩,(R u112 (R u96 Z3309 96) 112),Z4605⟩,⟨⟨Z1307,(R Z6789 u77 77),Z1307,Z1307⟩,(R u48 Z2407 48),Z3514,Z5068⟩⟩,⟨⟨⟨Z372,Z5480,Z372,Z372⟩,⟨(R u96 Z1606 96),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u117 Z2829 117),Z3860⟩,⟨⟨Z743,Z5862,Z743,Z743⟩,⟨(R u98 Z1955 98),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3109,Z4239⟩,⟨⟨Z1133,(R (R Z6354 u21 21) u85 85),Z1133,Z1133⟩,⟨(R u48 Z2261 48),(R Z7798 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3337,Z4689⟩,⟨⟨(R u89 Z1390 89),(R Z6856 u105 105),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u48 Z2471 48),Z3620,Z5116⟩⟩⟩,⟨⟨⟨⟨Z158,Z5184,Z158,Z158⟩,⟨(R u96 Z1452 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R (R Z2652 u36 36) u50 50) u51 51),Z3715⟩,⟨⟨Z522,Z5658,Z522,Z522⟩,⟨(R u96 Z1654 96),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2971 u50 50) u57 57),Z3885⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6012,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z2028,(R (R Z7577 u21 21) u85 85),Z2028,Z2028⟩,Z3191,Z4359⟩,⟨⟨(R Z1197 u85 85),Z6572,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2342 u105 105),Z3425,Z4848⟩⟩,⟨⟨⟨Z262,Z5263,Z262,Z262⟩,⟨(R u32 Z1533 32),(R (R Z7109 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2750,Z3771⟩,⟨⟨Z626,Z5741,Z626,Z626⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7411 u21 21) u77 77) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z3021 u51 51) u57 57),Z4075⟩,⟨⟨Z992,(R (R Z6172 u74 74) u75 75),Z992,Z992⟩,⟨Z2146,(R (R Z7661 u21 21) u85 85),Z2146,Z2146⟩,Z3258,Z4485⟩,⟨⟨(R u96 Z1236 96),Z6698,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2376 112),Z3465,Z5053⟩⟩,⟨⟨⟨Z316,Z5312,Z316,Z316⟩,⟨(R u32 Z1576 32),(R Z7157 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2797,Z3830⟩,⟨⟨Z697,Z5823,Z697,Z697⟩,⟨Z1899,(R Z7460 u77 77),Z1899,Z1899⟩,Z3074,Z4161⟩,⟨⟨Z1029,(R Z6272 u75 75),Z1029,Z1029⟩,⟨Z2223,(R (R Z7680 u21 21) u85 85),Z2223,Z2223⟩,Z3320,Z4615⟩,⟨⟨(R u89 Z1335 89),(R (R Z6794 u21 21) u85 85),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2428 112),Z3542,Z5072⟩⟩,⟨⟨⟨Z379,Z5505,Z379,Z379⟩,⟨(R u32 Z1631 32),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2847,Z3864⟩,⟨⟨(R Z774 u77 77),Z5869,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u98 Z1969 98),(R (R Z7509 u21 21) u85 85),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u117 Z3133 117),Z4255⟩,⟨⟨Z1140,(R (R Z6402 u21 21) u85 85),Z1140,Z1140⟩,⟨(R u112 Z2275 112),(R Z7802 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3357,Z4703⟩,⟨⟨(R u89 Z1401 89),(R Z6867 u105 105),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2476 112),Z3649,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z5191,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1466,(R Z7017 u105 105),Z1466,Z1466⟩,(R u100 Z2674 100),Z3739⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5686,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1658 96),(R (R (R Z7338 u21 21) u75 75) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2991,Z4027⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6046,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2045 48),(R Z7613 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3208,Z4387⟩,⟨⟨Z1201,(R Z6602 u105 105),Z1201,Z1201⟩,(R (R Z2346 u77 77) u105 105),Z3434,Z4904⟩⟩,⟨⟨⟨Z289,Z5267,Z289,Z289⟩,⟨(R u96 Z1547 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2759 u50 50) u53 53),Z3794⟩,⟨⟨Z633,Z5745,Z633,Z633⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R (R Z7428 u21 21) u77 77) u85 85),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,Z3032,Z4101⟩,⟨⟨Z1015,(R Z6200 u74 74),Z1015,Z1015⟩,⟨(R u98 Z2176 98),(R (R Z7665 u21 21) u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3262,Z4503⟩,⟨⟨(R u96 Z1244 96),(R Z6741 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2387 112),Z3496,Z5059⟩⟩,⟨⟨⟨Z336,Z5372,Z336,Z336⟩,⟨(R u32 Z1582 32),(R (R Z7193 u74 74) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2810 u51 51) u53 53),Z3847⟩,⟨⟨(R Z723 u74 74),Z5832,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1924,(R Z7476 u77 77),Z1924,Z1924⟩,Z3080,Z4181⟩,⟨⟨Z1038,(R Z6282 u75 75),Z1038,Z1038⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7685 u21 21) u85 85),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3324,Z4645⟩,⟨⟨(R u89 Z1342 89),(R (R Z6821 u21 21) u85 85),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2435 112),Z3575,Z5091⟩⟩,⟨⟨⟨Z401,Z5540,Z401,Z401⟩,⟨(R u32 Z1642 32),(R (R Z7265 u74 74) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2866,Z3873⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5879,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1990,(R Z7539 u105 105),Z1990,Z1990⟩,Z3158,Z4297⟩,⟨⟨(R Z1145 u85 85),(R (R Z6464 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z7823 u105 105),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,Z3385,Z4719⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2480 112),Z3668,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5217,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1505 89),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u117 (R u113 Z2713 113) 117),Z3760⟩,⟨⟨Z590,Z5707,Z590,Z590⟩,⟨(R u100 (R u98 Z1749 98) 100),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,(R (R Z2996 u114 114) u121 121),Z4039⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6092,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,Z3228,Z4411⟩,⟨⟨(R u32 Z1215 32),(R Z6632 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2350 48),Z3445,Z4926⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5293,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2774,Z3813⟩,⟨⟨(R Z644 u9 9),Z5751,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R (R Z3047 u115 115) u121 121),Z4111⟩,⟨⟨Z1019,(R Z6216 u74 74),Z1019,Z1019⟩,⟨Z2193,(R (R (R Z7669 u21 21) u85 85) u105 105),Z2193,Z2193⟩,(R u48 (R u32 Z3283 32) 48),Z4535⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R (R Z6767 u21 21) u75 75) u85 85),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R u48 Z2402 48),Z3505,Z5064⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5411,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1602 96),(R (R Z7201 u74 74) u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2822,Z3855⟩,⟨⟨Z738,Z5852,Z738,Z738⟩,⟨(R Z1945 u34 34),(R Z7488 u77 77),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z3103,Z4205⟩,⟨⟨Z1095,(R (R (R Z6304 u21 21) u77 77) u85 85),Z1095,Z1095⟩,⟨(R u48 Z2243 48),Z7775,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3328,Z4669⟩,⟨⟨Z1380,(R (R Z6825 u21 21) u85 85),Z1380,Z1380⟩,(R u48 Z2458 48),Z3616,Z5101⟩⟩,⟨⟨⟨Z471,Z5582,Z471,Z471⟩,⟨(R u96 Z1646 96),(R (R Z7298 u75 75) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2891,Z3877⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5930,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1997,(R Z7551 u105 105),Z1997,Z1997⟩,Z3167,Z4309⟩,⟨⟨Z1167,(R (R Z6472 u21 21) u85 85),Z1167,Z1167⟩,⟨Z2308,(R Z7828 u105 105),Z2308,Z2308⟩,Z3397,Z4727⟩,⟨⟨(R u32 Z1431 32),(R Z6964 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2485 112),Z3677,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5173,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1446 96),(R (R Z6977 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R (R Z2649 u36 36) u50 50) u51 51),Z3704⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5628,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z7306 u75 75) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2962,Z3882⟩,⟨⟨Z883,(R Z5964 u74 74),Z883,Z883⟩,⟨Z2024,(R (R Z7573 u21 21) u85 85),Z2024,Z2024⟩,Z3181,Z4339⟩,⟨⟨Z1192,(R (R Z6484 u21 21) u85 85),Z1192,Z1192⟩,Z2314,Z3420,Z4767⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5257,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1523 32),(R Z7088 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2734,Z3765⟩,⟨⟨(R Z617 u74 74),Z5728,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R Z7404 u77 77) u105 105),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,Z3006,Z4067⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6148,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7658 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3248,Z4449⟩,⟨⟨(R u96 Z1229 96),Z6680,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2363 48),Z3456,Z5007⟩⟩,⟨⟨⟨Z308,Z5306,Z308,Z308⟩,⟨(R u32 Z1573 32),(R Z7153 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2787,Z3827⟩,⟨⟨Z679,Z5815,Z679,Z679⟩,⟨(R Z1894 u53 53),(R Z7457 u77 77),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3054,Z4123⟩,⟨⟨Z1025,(R (R (R Z6248 u21 21) u75 75) u85 85),Z1025,Z1025⟩,⟨Z2208,(R (R Z7674 u21 21) u85 85),Z2208,Z2208⟩,(R u112 (R u96 Z3310 96) 112),Z4607⟩,⟨⟨Z1326,(R Z6790 u77 77),Z1326,Z1326⟩,(R u48 Z2408 48),Z3515,Z5069⟩⟩,⟨⟨⟨Z374,Z5484,Z374,Z374⟩,⟨(R u96 Z1607 96),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2833,Z3861⟩,⟨⟨Z748,Z5864,Z748,Z748⟩,⟨(R u98 Z1957 98),(R (R Z7506 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3115,Z4241⟩,⟨⟨Z1134,(R (R Z6355 u21 21) u85 85),Z1134,Z1134⟩,⟨(R u112 Z2269 112),(R Z7799 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3339,Z4691⟩,⟨⟨Z1395,(R Z6863 u105 105),Z1395,Z1395⟩,(R u112 Z2472 112),Z3642,Z5122⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z5185,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1456 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u100 Z2671 100),Z3716⟩,⟨⟨Z531,Z5679,Z531,Z531⟩,⟨(R u96 Z1655 96),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2984,Z3886⟩,⟨⟨Z920,Z6020,Z920,Z920⟩,⟨(R u48 Z2038 48),(R Z7598 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3205,Z4361⟩,⟨⟨(R Z1198 u85 85),Z6580,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2343 u77 77) u105 105),Z3427,Z4854⟩⟩,⟨⟨⟨Z263,Z5264,Z263,Z263⟩,⟨(R u32 Z1534 32),(R (R Z7110 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2754,Z3773⟩,⟨⟨Z627,Z5742,Z627,Z627⟩,⟨(R u100 (R u98 Z1845 98) 100),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,(R (R Z3023 u51 51) u57 57),Z4093⟩,⟨⟨Z993,(R (R (R Z6186 u21 21) u74 74) u85 85),Z993,Z993⟩,⟨(R Z2158 u34 34),(R (R Z7662 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3259,Z4489⟩,⟨⟨(R u96 Z1238 96),Z6706,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2378 112),Z3488,Z5056⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5362,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1578 32),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2807,Z3831⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5825,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u117 Z1905 117),(R Z7463 u77 77),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3075,Z4165⟩,⟨⟨Z1030,(R Z6274 u75 75),Z1030,Z1030⟩,⟨Z2232,(R (R Z7681 u21 21) u85 85),Z2232,Z2232⟩,Z3321,Z4619⟩,⟨⟨(R u89 Z1337 89),(R Z6799 u105 105),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2432 112),Z3564,Z5077⟩⟩,⟨⟨⟨Z380,Z5508,Z380,Z380⟩,⟨(R u32 Z1633 32),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2852,Z3866⟩,⟨⟨(R Z775 u75 75),Z5870,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1974,(R (R Z7510 u21 21) u85 85),Z1974,Z1974⟩,(R u117 Z3140 117),Z4259⟩,⟨⟨(R Z1142 u85 85),(R (R Z6404 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z7819 u105 105),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,Z3359,Z4711⟩,⟨⟨Z1404,(R Z6868 u105 105),Z1404,Z1404⟩,(R u112 Z2477 112),Z3651,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z5192,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1476,(R Z7018 u105 105),Z1476,Z1476⟩,(R (R Z2676 u114 114) u115 115),Z3756⟩,⟨⟨Z565,Z5692,Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2993 u114 114) u121 121),Z4033⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6048,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2050 48),(R Z7614 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3210,Z4399⟩,⟨⟨(R u32 Z1206 32),(R Z6603 u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R Z2347 u77 77) u105 105),Z3436,Z4905⟩⟩,⟨⟨⟨Z293,Z5280,Z293,Z293⟩,⟨(R u96 Z1548 96),(R (R Z7114 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u117 Z2764 117),Z3799⟩,⟨⟨Z634,Z5746,Z634,Z634⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,Z3035,Z4105⟩,⟨⟨Z1016,(R Z6202 u74 74),Z1016,Z1016⟩,⟨(R u98 Z2179 98),(R (R Z7666 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3264,Z4509⟩,⟨⟨(R u96 Z1245 96),(R (R Z6749 u74 74) u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2388 112),Z3500,Z5060⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5389,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7196 u74 74) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2813 u51 51) u53 53),Z3848⟩,⟨⟨Z735,Z5833,Z735,Z735⟩,⟨Z1927,(R Z7477 u77 77),Z1927,Z1927⟩,Z3099,Z4183⟩,⟨⟨Z1039,(R Z6288 u75 75),Z1039,Z1039⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7686 u21 21) u85 85),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3325,Z4649⟩,⟨⟨Z1348,(R (R (R Z6822 u21 21) u85 85) u105 105),Z1348,Z1348⟩,(R u112 Z2436 112),Z3613,Z5097⟩⟩,⟨⟨⟨Z403,Z5541,Z403,Z403⟩,⟨(R u96 Z1643 96),(R (R Z7273 u74 74) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2887,Z3874⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5883,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1992,Z7545,Z1992,Z1992⟩,Z3163,Z4299⟩,⟨⟨(R Z1146 u85 85),(R (R (R Z6466 u21 21) u85 85) u105 105),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z7825 u105 105),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,Z3393,Z4721⟩,⟨⟨(R u32 Z1425 32),(R (R Z6947 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2482 112),Z3670,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5230,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R (R Z7056 u21 21) u75 75) u85 85),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u117 (R u113 Z2718 113) 117),Z3761⟩,⟨⟨Z591,Z5720,Z591,Z591⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7370 u75 75) u105 105),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R (R Z2997 u114 114) u121 121),Z4043⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6102 u74 74),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u112 Z2070 112),(R (R Z7654 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3233,Z4415⟩,⟨⟨(R u32 Z1216 32),(R Z6648 u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2351 48),Z3446,Z4932⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5298,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1558 96),(R Z7145 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2775,Z3816⟩,⟨⟨Z671,Z5792,Z671,Z671⟩,⟨(R u100 Z1869 100),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R Z3049 u115 115) u121 121),Z4113⟩,⟨⟨Z1021,(R Z6220 u74 74),Z1021,Z1021⟩,⟨Z2202,(R (R (R Z7670 u21 21) u85 85) u105 105),Z2202,Z2202⟩,(R u48 (R u32 Z3284 32) 48),Z4539⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,(R u48 Z2403 48),Z3506,Z5065⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5417,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2823,Z3856⟩,⟨⟨Z739,Z5855,Z739,Z739⟩,⟨Z1948,(R (R Z7489 u21 21) u85 85),Z1948,Z1948⟩,Z3104,Z4211⟩,⟨⟨Z1114,(R Z6332 u77 77),Z1114,Z1114⟩,⟨(R u48 Z2249 48),(R Z7777 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3331,Z4677⟩,⟨⟨(R Z1382 u25 25),(R (R Z6826 u21 21) u85 85),(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u48 Z2461 48),Z3617,Z5103⟩⟩,⟨⟨⟨Z472,Z5586,Z472,Z472⟩,⟨(R u96 Z1647 96),(R (R Z7301 u75 75) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2892,Z3878⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5934,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2014,(R (R Z7569 u21 21) u85 85),Z2014,Z2014⟩,Z3175,Z4311⟩,⟨⟨Z1173,(R (R Z6474 u21 21) u85 85),Z1173,Z1173⟩,Z2310,Z3399,Z4731⟩,⟨⟨(R u32 Z1432 32),(R (R Z6973 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2487 112),Z3697,Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5178,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1450 96),(R (R Z6978 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2650 u50 50) u51 51),Z3706⟩,⟨⟨Z518,Z5649,Z518,Z518⟩,⟨(R u96 Z1652 96),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2965,Z3883⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z5982 u21 21) u85 85),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z2025,(R (R Z7575 u21 21) u85 85),Z2025,Z2025⟩,Z3182,Z4353⟩,⟨⟨Z1193,(R (R Z6488 u21 21) u85 85),Z1193,Z1193⟩,Z2315,Z3422,Z4773⟩⟩,⟨⟨⟨Z247,Z5260,Z247,Z247⟩,⟨(R u32 Z1531 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2748,Z3767⟩,⟨⟨Z621,Z5733,Z621,Z621⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7409 u77 77),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3009,Z4069⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6156,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7659 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3249,Z4457⟩,⟨⟨(R u96 Z1232 96),Z6686,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2364 48),Z3460,Z5028⟩⟩,⟨⟨⟨Z309,Z5307,Z309,Z309⟩,⟨(R u32 Z1574 32),(R Z7154 u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2795,Z3828⟩,⟨⟨Z680,Z5816,Z680,Z680⟩,⟨(R Z1896 u53 53),(R Z7458 u77 77),(R Z1896 u53 53),(R Z1896 u53 53)⟩,Z3066,Z4137⟩,⟨⟨Z1027,(R (R Z6268 u75 75) u105 105),Z1027,Z1027⟩,⟨Z2209,(R (R Z7675 u21 21) u85 85),Z2209,Z2209⟩,Z3318,Z4611⟩,⟨⟨Z1327,(R Z6791 u77 77),Z1327,Z1327⟩,(R u48 Z2410 48),Z3528,Z5070⟩⟩,⟨⟨⟨Z377,Z5501,Z377,Z377⟩,⟨(R u32 Z1628 32),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2838 u115 115),Z3862⟩,⟨⟨Z749,Z5866,Z749,Z749⟩,⟨(R u98 Z1967 98),(R (R Z7507 u21 21) u85 85),(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z3121,Z4249⟩,⟨⟨Z1138,(R (R Z6356 u21 21) u85 85),Z1138,Z1138⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z7800 u105 105),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,Z3351,Z4695⟩,⟨⟨(R u89 Z1397 89),(R Z6864 u105 105),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2473 112),Z3644,Z5127⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z5186,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1457 96),(R Z7002 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2672,Z3719⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5681,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1656 96),(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2985,Z3987⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6026,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u48 Z2039 48),(R Z7605 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3206,Z4363⟩,⟨⟨Z1199,Z6582,Z1199,Z1199⟩,(R (R Z2344 u77 77) u105 105),Z3428,Z4875⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5265,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1535 32),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2755 u50 50) u53 53),Z3774⟩,⟨⟨Z628,Z5743,Z628,Z628⟩,⟨(R u100 (R u98 Z1846 98) 100),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,(R (R Z3025 u51 51) u57 57),Z4095⟩,⟨⟨Z999,(R (R (R Z6188 u21 21) u74 74) u85 85),Z999,Z999⟩,⟨Z2159,(R (R Z7663 u21 21) u85 85),Z2159,Z2159⟩,Z3260,Z4493⟩,⟨⟨(R u96 Z1241 96),Z6710,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2385 112),Z3493,Z5057⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5368,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1580 32),(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2808 u51 51) u53 53),Z3832⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5826,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u117 Z1911 117),(R (R Z7469 u77 77) u105 105),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3077,Z4171⟩,⟨⟨Z1031,(R Z6276 u75 75),Z1031,Z1031⟩,⟨(R Z2236 u105 105),(R (R Z7682 u21 21) u85 85),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3322,Z4633⟩,⟨⟨(R u89 Z1338 89),(R (R Z6806 u21 21) u85 85),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2433 112),Z3566,Z5083⟩⟩,⟨⟨⟨Z382,Z5534,Z382,Z382⟩,⟨(R u32 Z1636 32),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2864,Z3868⟩,⟨⟨Z777,Z5871,Z777,Z777⟩,⟨Z1977,(R (R Z7511 u21 21) u85 85),Z1977,Z1977⟩,(R u117 Z3146 117),Z4279⟩,⟨⟨(R Z1143 u85 85),(R (R Z6460 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2280 112),(R Z7821 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3375,Z4713⟩,⟨⟨(R Z1411 u75 75),(R (R Z6889 u21 21) u85 85),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2478 112),Z3663,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z5203,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1482,(R Z7020 u105 105),Z1482,Z1482⟩,(R u117 (R u113 Z2708 113) 117),Z3758⟩,⟨⟨Z567,Z5704,Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2994 u114 114) u121 121),Z4035⟩,⟨⟨Z936,(R (R Z6054 u21 21) u85 85),Z936,Z936⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z7617 u105 105),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,Z3211,Z4403⟩,⟨⟨(R u32 Z1209 32),Z6624,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2348,Z3437,Z4910⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5284,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u117 Z2768 117),Z3800⟩,⟨⟨Z638,Z5748,Z638,Z638⟩,⟨(R u100 (R u98 Z1858 98) 100),(R (R (R Z7430 u21 21) u77 77) u85 85),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,Z3044,Z4107⟩,⟨⟨Z1017,(R (R Z6208 u74 74) u105 105),Z1017,Z1017⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R (R Z7667 u21 21) u85 85) u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,(R u48 (R u32 Z3274 32) 48),Z4511⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2389 112),Z3501,Z5061⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5393,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1600 96),(R (R Z7198 u74 74) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u117 Z2815 117),Z3852⟩,⟨⟨Z736,Z5836,Z736,Z736⟩,⟨Z1932,(R Z7486 u77 77),Z1932,Z1932⟩,Z3100,Z4187⟩,⟨⟨Z1040,(R Z6290 u75 75),Z1040,Z1040⟩,⟨(R Z2240 u75 75),(R (R Z7687 u21 21) u85 85),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3326,Z4661⟩,⟨⟨(R Z1359 u74 74),(R (R Z6823 u21 21) u85 85),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2456 48),Z3614,Z5098⟩⟩,⟨⟨⟨Z404,Z5564,Z404,Z404⟩,⟨(R u96 Z1644 96),(R (R Z7293 u75 75) u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2888,Z3875⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5887 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1993,(R Z7546 u105 105),Z1993,Z1993⟩,Z3165,Z4301⟩,⟨⟨Z1147,(R (R (R Z6468 u21 21) u85 85) u105 105),Z1147,Z1147⟩,⟨(R u112 Z2287 112),(R Z7826 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3394,Z4723⟩,⟨⟨(R u32 Z1426 32),(R Z6952 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2483 112),Z3672,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5242,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1520 32),(R Z7066 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u117 (R u113 Z2719 113) 117),Z3762⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5723,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1765,(R (R (R Z7399 u21 21) u77 77) u85 85),Z1765,Z1765⟩,(R Z2998 u114 114),Z4047⟩,⟨⟨Z967,(R Z6104 u74 74),Z967,Z967⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z7655 u21 21) u85 85),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,Z3234,Z4419⟩,⟨⟨(R u32 Z1218 32),Z6656,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2360 48),Z3452,Z4947⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5303,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1559 96),Z7150,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2776,Z3820⟩,⟨⟨Z676,Z5809,Z676,Z676⟩,⟨Z1871,(R Z7453 u77 77),Z1871,Z1871⟩,(R Z3050 u115 115),Z4115⟩,⟨⟨Z1022,(R Z6224 u74 74),Z1022,Z1022⟩,⟨Z2203,(R (R (R Z7671 u21 21) u85 85) u105 105),Z2203,Z2203⟩,(R u112 (R u96 Z3300 96) 112),Z4541⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z6784 u77 77),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u48 Z2404 48),Z3510,Z5066⟩⟩,⟨⟨⟨Z353,Z5453,Z353,Z353⟩,⟨(R u96 Z1604 96),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u117 Z2827 117),Z3858⟩,⟨⟨Z740,Z5856,Z740,Z740⟩,⟨(R Z1950 u34 34),(R (R Z7503 u21 21) u85 85),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3105,Z4229⟩,⟨⟨(R Z1119 u21 21),(R Z6340 u77 77),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2254 48),(R Z7781 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333,Z4681⟩,⟨⟨(R Z1383 u25 25),(R (R Z6827 u21 21) u85 85),(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R u48 Z2466 48),Z3618,Z5104⟩⟩,⟨⟨⟨Z475,Z5597,Z475,Z475⟩,⟨(R u96 Z1648 96),(R (R Z7303 u75 75) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2946,Z3879⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5943,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2016,(R (R Z7570 u21 21) u85 85),Z2016,Z2016⟩,Z3176,Z4315⟩,⟨⟨Z1180,(R (R Z6476 u21 21) u85 85),Z1180,Z1180⟩,Z2311,Z3412,Z4751⟩,⟨⟨(R u96 Z1440 96),(R (R Z6974 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3699,Z5160⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5183,Z141,Z141⟩,⟨(R u96 Z1451 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R (R Z2651 u36 36) u50 50) u51 51),Z3708⟩,⟨⟨Z519,Z5652,Z519,Z519⟩,⟨(R u96 Z1653 96),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2970 u50 50) u57 57),Z3884⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z6008,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z2027,(R (R Z7576 u21 21) u85 85),Z2027,Z2027⟩,Z3184,Z4355⟩,⟨⟨(R Z1196 u85 85),(R (R Z6492 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2316,Z3424,Z4779⟩⟩,⟨⟨⟨Z261,Z5262,Z261,Z261⟩,⟨(R u32 Z1532 32),(R Z7100 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2749,Z3769⟩,⟨⟨Z622,Z5738,Z622,Z622⟩,⟨(R u100 Z1796 100),(R Z7410 u77 77),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z3018,Z4073⟩,⟨⟨Z989,Z6160,Z989,Z989⟩,⟨Z2136,(R (R (R Z7660 u21 21) u85 85) u105 105),Z2136,Z2136⟩,Z3250,Z4463⟩,⟨⟨(R u96 Z1235 96),Z6692,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2375 112),Z3462,Z5051⟩⟩,⟨⟨⟨Z310,Z5309,Z310,Z310⟩,⟨(R u32 Z1575 32),(R Z7156 u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2796,Z3829⟩,⟨⟨Z695,Z5819,Z695,Z695⟩,⟨(R Z1897 u53 53),(R Z7459 u77 77),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3067,Z4147⟩,⟨⟨Z1028,(R Z6270 u75 75),Z1028,Z1028⟩,⟨Z2212,(R (R Z7679 u21 21) u85 85),Z2212,Z2212⟩,Z3319,Z4613⟩,⟨⟨Z1333,(R Z6792 u77 77),Z1333,Z1333⟩,(R u48 Z2411 48),Z3533,Z5071⟩⟩,⟨⟨⟨Z378,Z5502,Z378,Z378⟩,⟨(R u32 Z1629 32),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2841,Z3863⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5867,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u98 Z1968 98),(R (R Z7508 u21 21) u85 85),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R Z3127 u53 53) u57 57),Z4251⟩,⟨⟨Z1139,Z6380,Z1139,Z1139⟩,⟨(R u112 Z2274 112),(R Z7801 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3352,Z4701⟩,⟨⟨(R u89 Z1399 89),(R Z6865 u105 105),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2475 112),Z3647,Z5133⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z5189,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1458 96),(R Z7016 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u100 Z2673 100),Z3724⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5684,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1657 96),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2988,Z3995⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6036 u74 74),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2044 48),(R Z7612 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3207,Z4367⟩,⟨⟨(R Z1200 u85 85),(R Z6601 u105 105),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2345 u77 77),Z3433,Z4903⟩⟩,⟨⟨⟨Z288,Z5266,Z288,Z288⟩,⟨(R u96 Z1546 96),(R (R Z7112 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2756 u50 50) u53 53),Z3793⟩,⟨⟨Z632,Z5744,Z632,Z632⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,Z3031,Z4097⟩,⟨⟨Z1005,(R Z6198 u74 74),Z1005,Z1005⟩,⟨(R Z2162 u34 34),(R (R Z7664 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3261,Z4501⟩,⟨⟨(R u96 Z1242 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2386 112),Z3495,Z5058⟩⟩,⟨⟨⟨Z334,Z5371,Z334,Z334⟩,⟨(R u32 Z1581 32),(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2809 u51 51) u53 53),Z3842⟩,⟨⟨(R Z721 u77 77),Z5827,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7472 u77 77) u105 105),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3078,Z4177⟩,⟨⟨Z1037,(R Z6278 u75 75),Z1037,Z1037⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7683 u21 21) u85 85),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3323,Z4643⟩,⟨⟨(R u89 Z1340 89),(R Z6811 u105 105),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2434 112),Z3572,Z5087⟩⟩,⟨⟨⟨Z400,Z5537,Z400,Z400⟩,⟨(R u32 Z1638 32),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2865,Z3869⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5872,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1989,(R Z7532 u105 105),Z1989,Z1989⟩,(R Z3154 u121 121),Z4289⟩,⟨⟨(R Z1144 u85 85),(R (R Z6462 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2281 112),(R Z7822 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3382,Z4715⟩,⟨⟨Z1413,(R (R (R Z6920 u21 21) u75 75) u85 85),Z1413,Z1413⟩,(R u112 Z2479 112),Z3665,Z5141⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5211,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 Z1499 89),(R Z7021 u105 105),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u117 (R u113 Z2712 113) 117),Z3759⟩,⟨⟨Z588,Z5706,Z588,Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2995 u121 121),Z4037⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6084,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u112 Z2064 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3222,Z4407⟩,⟨⟨(R u32 Z1210 32),Z6628,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2349 48),Z3439,Z4916⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5287,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u117 Z2769 117),Z3810⟩,⟨⟨(R Z640 u9 9),Z5750,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u100 (R u98 Z1859 98) 100),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,(R (R Z3046 u115 115) u121 121),Z4109⟩,⟨⟨Z1018,(R Z6212 u74 74),Z1018,Z1018⟩,⟨Z2189,(R (R (R Z7668 u21 21) u85 85) u105 105),Z2189,Z2189⟩,(R u48 (R u32 Z3280 32) 48),Z4523⟩,⟨⟨(R u89 Z1281 89),(R (R Z6764 u75 75) u77 77),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2390 112),Z3503,Z5062⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5410,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z7200 u74 74) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2821,Z3854⟩,⟨⟨Z737,Z5837,Z737,Z737⟩,⟨Z1934,(R Z7487 u77 77),Z1934,Z1934⟩,Z3101,Z4199⟩,⟨⟨Z1041,(R (R (R Z6302 u21 21) u77 77) u85 85),Z1041,Z1041⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7769 u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3327,Z4667⟩,⟨⟨Z1360,(R (R Z6824 u21 21) u85 85),Z1360,Z1360⟩,(R u48 Z2457 48),Z3615,Z5100⟩⟩,⟨⟨⟨Z405,Z5565,Z405,Z405⟩,⟨(R u96 Z1645 96),(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2890,Z3876⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z5906 u21 21) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1996,(R Z7548 u105 105),Z1996,Z1996⟩,Z3166,Z4307⟩,⟨⟨Z1148,(R (R Z6470 u21 21) u85 85),Z1148,Z1148⟩,⟨Z2305,(R Z7827 u105 105),Z2305,Z2305⟩,Z3395,Z4725⟩,⟨⟨(R u32 Z1430 32),(R (R Z6959 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2484 112),Z3675,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5247,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1521 32),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u117 (R u113 Z2724 113) 117),Z3763⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5724,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R (R Z1786 u36 36) u51 51),(R Z7402 u77 77),(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,Z2999,Z4049⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6122 u21 21) u85 85),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R (R Z7656 u21 21) u85 85),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,Z3235,Z4441⟩,⟨⟨(R u32 Z1219 32),Z6664,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2361 48),Z3454,Z4948⟩⟩,⟨⟨⟨Z300,Z5304,Z300,Z300⟩,⟨(R u96 Z1560 96),Z7151,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2780,Z3821⟩,⟨⟨Z677,Z5810,Z677,Z677⟩,⟨Z1886,(R (R Z7454 u77 77) u105 105),Z1886,Z1886⟩,(R (R Z3051 u115 115) u121 121),Z4117⟩,⟨⟨Z1023,(R Z6228 u74 74),Z1023,Z1023⟩,⟨Z2204,(R (R (R Z7672 u21 21) u85 85) u105 105),Z2204,Z2204⟩,(R u112 (R u96 Z3306 96) 112),Z4551⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6787 u77 77),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u48 Z2405 48),Z3512,Z5067⟩⟩,⟨⟨⟨Z354,Z5459,Z354,Z354⟩,⟨(R u96 Z1605 96),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u117 Z2828 117),Z3859⟩,⟨⟨Z741,Z5857,Z741,Z741⟩,⟨(R u98 Z1951 98),(R (R Z7504 u21 21) u85 85),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3108,Z4235⟩,⟨⟨Z1121,(R (R Z6353 u21 21) u85 85),Z1121,Z1121⟩,⟨(R u48 Z2255 48),(R Z7797 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3335,Z4683⟩,⟨⟨(R u89 Z1388 89),(R Z6849 u105 105),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2467 48),Z3619,Z5110⟩⟩,⟨⟨⟨Z478,Z5603,Z478,Z478⟩,⟨(R u96 Z1649 96),(R (R Z7304 u75 75) u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2958,Z3880⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5951,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2021,(R (R (R Z7571 u21 21) u85 85) u105 105),Z2021,Z2021⟩,Z3179,Z4333⟩,⟨⟨Z1181,(R (R Z6478 u21 21) u85 85),Z1181,Z1181⟩,Z2312,Z3417,Z4757⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z6975 u21 21) u85 85) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2628,Z3701,Z5164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20044 ok20044)
