import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s18608 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1117024657037197379) (lf 286731) (lf 286731)) (node (lf 3288670225) (lf 9224480033421971603530) (lf 3288670225) (lf 3288670225)) (lf 8191327264458147414166) (lf 3457325)) (node (node (lf 918828892453707908) (lf 6125057699778824273932) (lf 918828892453707908) (lf 918828892453707908)) (lf 12416524441) (lf 17114587343) (lf 3482023)) (node (node (lf 118757524684936) (lf 115458787917846) (lf 118757524684936) (lf 118757524684936)) (lf 1630279) (lf 132506990739664) (lf 918820090991108124)) (node (node (lf 57727112241189) (lf 115459861659686) (lf 57727112241189) (lf 57727112241189)) (lf 999913480378728646) (lf 1139548161054703836) (lf 963865983540813870))) (node (node (node (lf 10134610055) (lf 7896134291938117009438) (lf 10134610055) (lf 10134610055)) (lf 12550856851) (lf 16711885001) (lf 3440961)) (node (node (lf 1187857) (lf 8707773006888699510796) (lf 1187857) (lf 1187857)) (lf 4094074909) (lf 15436906690) (lf 3277179)) (node (node (lf 761885) (lf 134150485868566) (lf 761885) (lf 761885)) (lf 12101532535098593321030) (lf 1135041811574325428) (lf 900806791724818462)) (node (node (lf 101716168319113) (lf 135253218738246) (lf 101716168319113) (lf 101716168319113)) (lf 14027448525) (lf 3219847) (lf 963870381587218467))) (node (node (node (lf 92919001391241) (lf 7305649318299359805448) (lf 92919001391241) (lf 92919001391241)) (lf 1499191) (lf 1126021967399051474) (lf 3260747)) (node (node (lf 1728659) (lf 9224119712466432475150) (lf 1728659) (lf 1728659)) (lf 4228341791) (lf 66528037642313) (lf 900799095143686160)) (node (node (lf 319523) (lf 134151425392676) (lf 319523) (lf 319523)) (lf 99740291233316286277107722) (lf 1144050110474928310) (lf 1144001175226966046)) (node (node (lf 11068316686594672459788) (lf 1900648) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 120410953375891) (lf 3211535) (lf 963882476215304227))) (node (node (node (lf 42333143965709) (lf 108860778528776) (lf 42333143965709) (lf 42333143965709)) (lf 1515577) (lf 16980353229) (lf 3539287)) (node (node (lf 1252047979033116695) (lf 135249460641806) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 17114325151) (lf 1941613) (lf 900803493189935128)) (node (node (lf 1324083581899038754) (lf 108862791794726) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1062970472298815690) (lf 69827377979451) (lf 927836086473351212)) (node (node (lf 11142112670088899641358) (lf 9224281872839343685702) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 47834326425623) (lf 3359007) (lf 1144027563506122819)))) (node (node (node (node (lf 1204359) (lf 1135043453861691427) (lf 1204359) (lf 1204359)) (node (lf 11879702697) (lf 129756465823826) (lf 11879702697) (lf 11879702697)) (lf 9076798001593970114710) (lf 3440943)) (node (node (lf 43433863553039) (lf 7748380185467472363532) (lf 43433863553039) (lf 43433863553039)) (lf 1531963) (lf 1827037) (lf 3309941)) (node (node (lf 2080612363) (lf 134150485868566) (lf 2080612363) (lf 2080612363)) (lf 1468220762757849154) (lf 2007157) (lf 954848888547205148)) (node (node (lf 89464347826477860678582308) (lf 129753513033766) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 999913480378695822) (lf 1139544861982818492) (lf 1116988373153112110))) (node (node (node (lf 13355901063) (lf 7896026211044618059816) (lf 13355901063) (lf 13355901063)) (lf 12483723410) (lf 1794139) (lf 3547567)) (node (node (lf 10035389090457605750792) (lf 82472901722126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8389107741) (lf 16443613413) (lf 3473789)) (node (node (lf 120958896808076) (lf 7305658340891777351716) (lf 120958896808076) (lf 120958896808076)) (lf 114912455614601) (lf 66528440148023) (lf 927828389891956766)) (node (node (lf 6789194545579406164104) (lf 129755928952906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027432137) (lf 3293443) (lf 1135007169977434147))) (node (node (node (lf 7379454313395251101828) (lf 7748380183268449107976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12416639143) (lf 8389369947) (lf 3440975)) (node (node (lf 5704687645) (lf 1163278) (lf 5704687645) (lf 5704687645)) (lf 4228243487) (lf 1621357445551554600) (lf 927820693310562320)) (node (node (lf 1315079681179164706) (lf 108862657576996) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 113263389532354) (lf 13872496542763149099064) (lf 927833887449874467)) (node (node (lf 11879686285) (lf 1933420) (lf 11879686285) (lf 11879686285)) (lf 981901281160872082) (lf 3178773) (lf 1117004865827602467))) (node (node (node (lf 9887797121271134789642) (lf 115457848393736) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8120639543) (lf 6376087583) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 7305649325995941199894) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564849) (lf 62129722466349) (lf 963853888912646168)) (node (node (lf 96218610196615) (lf 129753513033766) (lf 96218610196615) (lf 96218610196615)) (lf 1062970472298815628) (lf 139105067032763) (lf 981891932693938220)) (node (node (lf 12819226791) (lf 8560235117180634153034) (lf 12819226791) (lf 12819226791)) (lf 103367511432038939215151126) (lf 3260709) (lf 1117009263874179107)))) (node (node (node (node (lf 9463472261) (lf 6198817661073102192664) (lf 9463472261) (lf 9463472261)) (node (lf 11879686289) (lf 137455463252086) (lf 11879686289) (lf 11879686289)) (lf 8120901657) (lf 3359031)) (node (node (lf 96217938927759) (lf 108861046964236) (lf 96217938927759) (lf 96217938927759)) (lf 1564859) (lf 1810641) (lf 3309943)) (node (node (lf 6107160587) (lf 7748542320551616135190) (lf 6107160587) (lf 6107160587)) (lf 127008023044231) (lf 1675405039931916340) (lf 1134992876326117404)) (node (node (lf 92919941079177) (lf 137450094542886) (lf 92919941079177) (lf 92919941079177)) (lf 7583965263) (lf 140204578889919) (lf 918833285130780707))) (node (node (node (lf 22541666230281) (lf 6051171642093026263048) (lf 22541666230281) (lf 22541666230281)) (lf 11363716799950966136868) (lf 8255135827) (lf 3293511)) (node (node (lf 114908697059465) (lf 7748371179367729233934) (lf 114908697059465) (lf 114908697059465)) (lf 16980091067) (lf 16577798375) (lf 684626310546522128)) (node (node (lf 6375596047) (lf 9002758795676143108132) (lf 6375596047) (lf 6375596047)) (lf 128107668906121) (lf 136905775440055) (lf 981871586225446942)) (node (node (lf 12550791341) (lf 137452510462026) (lf 12550791341) (lf 12550791341)) (lf 14027399313) (lf 3416479) (lf 1080966172667043898))) (node (node (node (lf 1006739467) (lf 111059801817096) (lf 1006739467) (lf 1006739467)) (lf 12819292327) (lf 8389369885) (lf 3227987)) (node (node (lf 1237015) (lf 7748542316153569624078) (lf 1237015) (lf 1237015)) (lf 12819325103) (lf 9150666052579048063176) (lf 981863889644052496)) (node (node (lf 125905692598437) (lf 115459727441956) (lf 125905692598437) (lf 125905692598437)) (lf 59928551710733) (lf 136905641238713) (lf 1080956277062393896)) (node (node (lf 15906218149) (lf 2015350) (lf 15906218149) (lf 15906218149)) (lf 134704738771155) (lf 3211543) (lf 954876376337989667))) (node (node (node (lf 112710479126669) (lf 129751499767816) (lf 112710479126669) (lf 112710479126669)) (lf 8120639513) (lf 8523603999) (lf 3228003)) (node (node (lf 7896026205551489900678) (lf 90170020102166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104466222612656) (lf 130307497500845) (lf 1134990677302861848)) (node (node (lf 127005875298439) (lf 137450094542886) (lf 127005875298439) (lf 127005875298439)) (lf 12322848423588720590862) (lf 138555311210682) (lf 1135001672419401772)) (node (node (lf 1450033) (lf 9003056054142271029322) (lf 1450033) (lf 1450033)) (lf 119311441649815) (lf 3211559) (lf 981902372551442467)))) (node (node (node (node (lf 9597689991) (lf 8043591149838238384156) (lf 9597689991) (lf 9597689991)) (lf 16174686353) (lf 14564384921) (lf 3391803)) (node (node (lf 927828394321764486) (lf 1146892) (lf 927828394321764486) (lf 927828394321764486)) (lf 1548349) (lf 194620672196642) (lf 3449251)) (node (node (lf 1270064576834273290) (lf 8560235088593331830806) (lf 1270064576834273290) (lf 1270064576834273290)) (lf 8486466154191170060422) (lf 1135043461982748884) (lf 783713201077731358)) (node (node (lf 128105521160359) (lf 127556637229126) (lf 128105521160359) (lf 128105521160359)) (lf 5436448785) (lf 140204511576254) (lf 981891933230809140))) (node (node (node (lf 1188972293469110281) (lf 8559964864919107715080) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 16443220149) (lf 122610245066955) (lf 3457353)) (node (node (lf 936845489248256136) (lf 9224110705267177717774) (lf 936845489248256136) (lf 936845489248256136)) (lf 12684992669) (lf 16577781927) (lf 711647910458277904)) (node (node (lf 122058542669974) (lf 115459727441956) (lf 122058542669974) (lf 122058542669974)) (lf 1044953874296258696) (lf 1144050661371723990) (lf 1116979577060089886)) (node (node (lf 1523884) (lf 134154512400466) (lf 1523884) (lf 1523884)) (lf 1522263958689046594) (lf 3326217) (lf 1080973869248479299))) (node (node (node (lf 5033287691) (lf 1114120) (lf 5033287691) (lf 5033287691)) (lf 16577388711) (lf 14832853149) (lf 3391829)) (node (node (lf 47832447049751) (lf 9076743918260092289038) (lf 47832447049751) (lf 47832447049751)) (lf 12819292319) (lf 9150666052578913616040) (lf 1143993478645571600)) (node (node (lf 1026915284316102788) (lf 135250937036836) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 130306960629963) (lf 1121531562716496056) (lf 900814488306475052)) (node (node (lf 97318390243469) (lf 137455463252086) (lf 97318390243469) (lf 97318390243469)) (lf 134155184283858) (lf 3195163) (lf 1080977167783411779))) (node (node (node (lf 774704907479523460) (lf 7453124193896525578252) (lf 774704907479523460) (lf 774704907479523460)) (lf 16711622839) (lf 14967070879) (lf 3309929)) (node (node (lf 10330573028832560988168) (lf 91269531746326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 680003) (lf 1135039063399170220) (lf 711654507528044572)) (node (node (lf 1035927981128999046) (lf 111061815083046) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 122609439695047) (lf 14020088513050138345532) (lf 918829986596020270)) (node (node (lf 7583703087) (lf 134153975529546) (lf 7583703087) (lf 7583703087)) (lf 118211661586583) (lf 3375401) (lf 1117012562409111587))))) (node (node (node (node (node (lf 141841429446666) (lf 1135039055815114787) (lf 141841429446666) (lf 141841429446666)) (node (lf 7583703081) (lf 8707908153360427843666) (lf 7583703081) (lf 7583703081)) (lf 9076798002144061571222) (lf 3506477)) (node (node (lf 1171471) (lf 90169349013516) (lf 1171471) (lf 1171471)) (lf 16711622825) (lf 14966972575) (lf 3506545)) (node (node (lf 118759605084310) (lf 127553416003606) (lf 118759605084310) (lf 118759605084310)) (lf 47834058006599) (lf 132506990739632) (lf 918820090991370268)) (node (node (lf 57727112241161) (lf 9002956955159259398182) (lf 57727112241161) (lf 57727112241161)) (lf 8191291231262545068174) (lf 1139548161054703804) (lf 981880382318559267))) (node (node (node (lf 11208351879) (lf 9150512888952648220702) (lf 11208351879) (lf 11208351879)) (lf 102266796671122) (lf 14564270233) (lf 3473729)) (node (node (lf 9346855575561) (lf 8560235083095773691916) (lf 9346855575561) (lf 9346855575561)) (lf 8389107765) (lf 15906709733) (lf 3309947)) (node (node (lf 12617752716) (lf 135249997512726) (lf 12617752716) (lf 12617752716)) (lf 12101460473106039095304) (lf 2023543) (lf 900806791725080606)) (node (node (lf 128105521160357) (lf 137452242026566) (lf 128105521160357) (lf 128105521160357)) (lf 14027448521) (lf 3227907) (lf 981884780365135907))) (node (node (node (lf 110512261243017) (lf 7748371176069194350600) (lf 110512261243017) (lf 110512261243017)) (lf 65424633159703) (lf 1126021967399051466) (lf 3342667)) (node (node (lf 3557007385) (lf 108861181181966) (lf 3557007385) (lf 3557007385)) (lf 4228309039) (lf 66528037642281) (lf 918813493921341456)) (node (node (lf 1351717) (lf 137449960325156) (lf 1351717) (lf 1351717)) (lf 99740291233317385788735498) (lf 2039929) (lf 774711499381112872)) (node (node (lf 11068532865974057410596) (lf 134155988795496) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 981902380739748034) (lf 3244303) (lf 981896874993221667))) (node (node (node (lf 42334217707533) (lf 111059801817096) (lf 42334217707533) (lf 42334217707533)) (lf 3825655861) (lf 14832738461) (lf 3318163)) (node (node (lf 118208171548823) (lf 137448483930126) (lf 118208171548823) (lf 118208171548823)) (lf 1441185969646010416) (lf 68726792478765) (lf 927825091356811288)) (node (node (lf 1324087979945549858) (lf 111061815083046) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1062963875027697804) (lf 68727732002907) (lf 954857684640038947)) (node (node (lf 1360121175547961382) (lf 115462009143366) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 65426781003799) (lf 3490079) (lf 963886874261880867)))) (node (node (node (node (lf 1597575) (lf 1144050653250650147) (lf 1597575) (lf 1597575)) (node (lf 11879702673) (lf 137453047332946) (lf 11879702673) (lf 11879702673)) (lf 1777753) (lf 3457327)) (node (node (lf 43433863667727) (lf 8707610877302113878028) (lf 43433863667727) (lf 43433863667727)) (lf 1414197357364871227) (lf 1827033) (lf 3342709)) (node (node (lf 3959676957) (lf 135249997512726) (lf 3959676957) (lf 3959676957)) (lf 118211393167559) (lf 68727597867093) (lf 963856087936163868)) (node (node (lf 89464347790445215167578120) (lf 9224434977634488516646) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 999912930287337614) (lf 2089087) (lf 1135002771930857507))) (node (node (node (lf 13356032135) (lf 7896161328929044070458) (lf 13356032135) (lf 13356032135)) (lf 12483739794) (lf 6241869907) (lf 3162439)) (node (node (lf 10035389090457605734408) (lf 7453160223793056235534) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685107381) (lf 15906676901) (lf 3383707)) (node (node (lf 120958896808076) (lf 7453232293481722200100) (lf 120958896808076) (lf 120958896808076)) (lf 128107668906183) (lf 69826975031351) (lf 954849988058570782)) (node (node (lf 8560118009301034123428) (lf 1654858) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16174948557) (lf 3318163) (lf 918836583665786938))) (node (node (node (lf 7379454317793297612932) (lf 91268592222216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12416639127) (lf 6241820749) (lf 3490127)) (node (node (lf 151738242007064) (lf 135249460641806) (lf 151738242007064) (lf 151738242007064)) (lf 8523341871) (lf 136904835915945) (lf 954842291477176336)) (node (node (lf 1315079681447600162) (lf 9076689887159191650340) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 119860459299010) (lf 136905775554793) (lf 963862685005709347)) (node (node (lf 15906250925) (lf 134156257230956) (lf 15906250925) (lf 15906250925)) (lf 981902380672499858) (lf 3277077) (lf 1135019264605519907))) (node (node (node (lf 95117487743109) (lf 9002956938666584981512) (lf 95117487743109) (lf 95117487743109)) (lf 3825639465) (lf 6376054863) (lf 3539297)) (node (node (lf 7895918115861830975622) (lf 7453223278585886048278) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548473) (lf 68726792233005) (lf 981868287690563608)) (node (node (lf 127005875314855) (lf 1359910) (lf 127005875314855) (lf 127005875314855)) (lf 1695823) (lf 140204578660539) (lf 1080958476085461027)) (node (node (lf 11745419407) (lf 115462277578826) (lf 11745419407) (lf 11745419407)) (lf 119311441748167) (lf 3309861) (lf 1135023662652096547)))) (node (node (node (node (lf 11074084997) (lf 6715371531134182948888) (lf 11074084997) (lf 11074084997)) (lf 16174686381) (lf 14564384981) (lf 3408183)) (node (node (lf 113811198713999) (lf 115458116829196) (lf 113811198713999) (lf 113811198713999)) (lf 16845889723) (lf 1777873) (lf 3342711)) (node (node (lf 6107389983) (lf 8560199059796312801302) (lf 6107389983) (lf 6107389983)) (lf 8486466157489772093634) (lf 1675407238955171892) (lf 1144000075715338268)) (node (node (lf 128104447402149) (lf 9224471006431507546150) (lf 128104447402149) (lf 128104447402149)) (lf 5436465169) (lf 140204511772894) (lf 954862082686615587))) (node (node (node (lf 40133852274697) (lf 7748272096877392019464) (lf 40133852274697) (lf 40133852274697)) (lf 12416622757) (lf 8255135819) (lf 3342663)) (node (node (lf 97316510998665) (lf 8707601871202370748430) (lf 97316510998665) (lf 97316510998665)) (lf 12685058221) (lf 15638257863) (lf 702640709056036880)) (node (node (lf 10551960982613777367054) (lf 9224119724561060380708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1044953874766045382) (lf 136905775308983) (lf 981891931754414110)) (node (node (lf 12483674284) (lf 127557442535506) (lf 12483674284) (lf 12483674284)) (lf 16174948497) (lf 3449251) (lf 927851479636181059))) (node (node (node (lf 106507) (lf 115457848393736) (lf 106507) (lf 106507)) (lf 12819292311) (lf 14832853205) (lf 3277139)) (node (node (lf 30238650343447) (lf 8560199055398266290190) (lf 30238650343447) (lf 30238650343447)) (lf 12819325087) (lf 8855486620552901755048) (lf 1080943082922860560)) (node (node (lf 99517413499013) (lf 9076743930354720194596) (lf 99517413499013) (lf 99517413499013)) (lf 12249124504285802504266) (lf 136904835801273) (lf 1116985074618228776)) (node (node (lf 12684992653) (lf 2048122) (lf 12684992653) (lf 12684992653)) (lf 134705007206611) (lf 3277079) (lf 963883575726948387))) (node (node (node (lf 112711552868493) (lf 134149546344456) (lf 112711552868493) (lf 112711552868493)) (lf 12416639157) (lf 14967070935) (lf 3260771)) (node (node (lf 7896026205551422750854) (lf 9002749780780306956310) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1597507) (lf 139104127393965) (lf 1134990677303123992)) (node (node (lf 819750800968704134) (lf 108862791794726) (lf 819750800968704134) (lf 819750800968704134)) (lf 114912858300615) (lf 139654822838458) (lf 1144008871808360492)) (node (node (lf 3288719405) (lf 9076843030437243453514) (lf 3288719405) (lf 3288719405)) (lf 122609976631495) (lf 3260711) (lf 1117010363385823267)))) (node (node (node (node (lf 10134560903) (lf 7896161312436369653788) (lf 10134560903) (lf 10134560903)) (lf 12550856885) (lf 14564368585) (lf 3350935)) (node (node (lf 927837190414786694) (lf 135249326424076) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094124077) (lf 1892581) (lf 3162491)) (node (node (lf 1270064576834289674) (lf 115458787917846) (lf 1270064576834289674) (lf 1270064576834289674)) (lf 8486466157489704943750) (lf 1135043461982748852) (lf 810734798842003486)) (node (node (lf 128104447402121) (lf 129755660517446) (lf 128104447402121) (lf 128104447402121)) (lf 7583965257) (lf 140204243140798) (lf 1116991671687872547))) (node (node (node (lf 1188989886728962057) (lf 9002686722688942260232) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16443154597) (lf 138003676356811) (lf 3490121)) (node (node (lf 936845489248239752) (lf 91268994875406) (lf 936845489248239752) (lf 936845489248239752)) (lf 16980091053) (lf 15503777959) (lf 783705503086960656)) (node (node (lf 122058542669966) (lf 127554355527716) (lf 122058542669966) (lf 122058542669966)) (lf 1044953874766045320) (lf 1144050661371723958) (lf 1134993975837745182)) (node (node (lf 1523886) (lf 135254024044626) (lf 1523886) (lf 1523886)) (lf 1522266157712302146) (lf 3178765) (lf 1117002666804314179))) (node (node (node (lf 614411) (lf 134149546344456) (lf 614411) (lf 614411)) (lf 16577388695) (lf 14832804045) (lf 3473749)) (node (node (lf 1252030385236410391) (lf 127552879132686) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 17114325175) (lf 8255283307) (lf 711652306357305368)) (node (node (lf 1026919682362613892) (lf 137449960325156) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 121509793849485) (lf 1121530463204868280) (lf 918828887084204067)) (node (node (lf 103915460010125) (lf 7748542346939895201862) (lf 103915460010125) (lf 103915460010125)) (lf 134155184308437) (lf 3244315) (lf 1117005965339246659))) (node (node (node (lf 918820095555379332) (lf 78074720927756) (lf 918820095555379332) (lf 918820095555379332)) (lf 12416622761) (lf 14967038159) (lf 3178861)) (node (node (lf 101715094462601) (lf 91269531746326) (lf 101715094462601) (lf 101715094462601)) (lf 1630403) (lf 1135037413527748780) (lf 783712101566103580)) (node (node (lf 1035927981531652230) (lf 9002920926362240368678) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 113813078204559) (lf 14020088509751603462204) (lf 927837185984806947)) (node (node (lf 3288703017) (lf 135253487173706) (lf 3288703017) (lf 3288703017)) (lf 135804116164759) (lf 3424553) (lf 1135026961187029027))))) (node (node (node (node (node (lf 1106053) (lf 1135039055815114819) (lf 1106053) (lf 1106053)) (node (lf 7583703057) (lf 9003056058540317540434) (lf 7583703057) (lf 7583703057)) (lf 9076770979996205891734) (lf 3359023)) (node (node (lf 25840603766799) (lf 91268860657676) (lf 25840603766799) (lf 25840603766799)) (lf 16711622809) (lf 17114587295) (lf 3178869)) (node (node (lf 972878684850667656) (lf 129752439291926) (lf 972878684850667656) (lf 972878684850667656)) (lf 1468216364308684866) (lf 132506990543024) (lf 927827290380328988)) (node (node (lf 57727112224777) (lf 9224317884044176670758) (lf 57727112224777) (lf 57727112224777)) (lf 936862535504150670) (lf 1139548161054572732) (lf 981880382318731310))) (node (node (node (lf 13355835527) (lf 9371873817837565493278) (lf 13355835527) (lf 13355835527)) (lf 12483739828) (lf 16711884953) (lf 3506497)) (node (node (lf 26939175854093) (lf 9076743917160580661260) (lf 26939175854093) (lf 26939175854093)) (lf 4094009373) (lf 16443580645) (lf 3391869)) (node (node (lf 14765236364) (lf 137449020801046) (lf 14765236364) (lf 14765236364)) (lf 12101532530700077023240) (lf 69827109511255) (lf 918821190502735902)) (node (node (lf 128104447385737) (lf 115462277578826) (lf 128104447385737) (lf 128104447385737)) (lf 16174948559) (lf 3252619) (lf 981891933365026870))) (node (node (node (lf 6198790635083801870468) (lf 90169080578056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11437260579666835849238) (lf 1126020867820241098) (lf 3457357)) (node (node (lf 5704491033) (lf 111060204470286) (lf 5704491033) (lf 5704491033)) (lf 4228309023) (lf 62129453998121) (lf 918813493921603600)) (node (node (lf 29140078370853) (lf 7453376408669798318116) (lf 29140078370853) (lf 29140078370853)) (lf 120410416455883) (lf 66528440393833) (lf 900812289283219496)) (node (node (lf 11068532865974057410572) (lf 135255500439656) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 8043744303020015894674) (lf 3490065) (lf 1080976068271767587))) (node (node (node (lf 42334217805837) (lf 9002920909869565952008) (lf 42334217805837) (lf 42334217805837)) (lf 3825655849) (lf 16980353181) (lf 3440993)) (node (node (lf 118209782161559) (lf 6125057705276382412822) (lf 118209782161559) (lf 118209782161559)) (lf 1564861) (lf 68727060930637) (lf 927825091357073432)) (node (node (lf 1324087980348203042) (lf 115459861659686) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 8707854109071898132620) (lf 69827243499579) (lf 963864884028997667)) (node (node (lf 11879702695) (lf 9224317901636362715206) (lf 11879702695) (lf 11879702695)) (lf 65426780905495) (lf 3178789) (lf 981901273039798307)))) (node (node (node (node (lf 1597587) (lf 1144052852273938467) (lf 1597587) (lf 1597587)) (node (lf 16174686383) (lf 137454523727976) (lf 16174686383) (lf 16174686383)) (lf 5973401673) (lf 3506479)) (node (node (lf 9961448981879765196810) (lf 91268860657676) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 1548475) (lf 1827025) (lf 3252619)) (node (node (lf 6107160605) (lf 137449020801046) (lf 6107160605) (lf 6107160605)) (lf 127008023109831) (lf 68727597867061) (lf 981870486713819164)) (node (node (lf 97318121824421) (lf 134151559610406) (lf 97318121824421) (lf 97318121824421)) (lf 1712209) (lf 69827243728991) (lf 1135002771931029550))) (node (node (node (lf 7305658333200028598407) (lf 8559919828922833928200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482805) (lf 6376087635) (lf 3211591)) (node (node (lf 79724190736521) (lf 82472901722126) (lf 79724190736521) (lf 79724190736521)) (lf 12685107373) (lf 16443547813) (lf 3473791)) (node (node (lf 1302559) (lf 7748380198661611896868) (lf 1302559) (lf 1302559)) (lf 119310502125705) (lf 1684412239320891446) (lf 963857187447529502)) (node (node (lf 8560118009301034123400) (lf 134153975529546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14027432081) (lf 3326211) (lf 954865381221548067))) (node (node (node (lf 7379454317793767399558) (lf 9002758780282980319240) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16577405111) (lf 8389369933) (lf 3162451)) (node (node (lf 151738242203672) (lf 137448483930126) (lf 151738242203672) (lf 151738242203672)) (lf 8523341855) (lf 128108608430249) (lf 954842291477438480)) (node (node (lf 99517413531813) (lf 111061680865316) (lf 99517413531813) (lf 99517413531813)) (lf 119860593516738) (lf 136905775456441) (lf 981877083783626787)) (node (node (lf 12684992677) (lf 137454792163436) (lf 12684992677) (lf 12684992677)) (lf 7852433491) (lf 3293461) (lf 1135019264605519939))) (node (node (node (lf 112709673787525) (lf 127552476479496) (lf 112709673787525) (lf 112709673787525)) (lf 3825541145) (lf 6376054815) (lf 3162467)) (node (node (lf 7896026205551489900690) (lf 7748371183765775745046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1548465) (lf 13429788193594314407980) (lf 981891931351760920)) (node (node (lf 100617059360903) (lf 134151559610406) (lf 100617059360903) (lf 100617059360903)) (lf 43435743043599) (lf 139654890217690) (lf 1080958476085649452)) (node (node (lf 12819226767) (lf 8707908148962381332554) (lf 12819226767) (lf 12819226767)) (lf 135804250415315) (lf 3326245) (lf 1144030862041055267)))) (node (node (node (node (lf 11074117765) (lf 7895963151853741735960) (lf 11074117765) (lf 11074117765)) (lf 11879653521) (lf 14564384969) (lf 3424567)) (node (node (lf 113811198828687) (lf 127552744914956) (lf 113811198828687) (lf 113811198828687)) (lf 16845889723) (lf 122060556402896) (lf 3408249)) (node (node (lf 1270046982769180682) (lf 111060741341206) (lf 1270046982769180682) (lf 1270046982769180682)) (lf 7896134315035445444742) (lf 139104933028021) (lf 774706000279396382)) (node (node (lf 128104984289447) (lf 111063962566726) (lf 128104984289447) (lf 128104984289447)) (lf 5436448841) (lf 140204511772862) (lf 963869282075574307))) (node (node (node (lf 40134926016521) (lf 8559928836122088685576) (lf 40134926016521) (lf 40134926016521)) (lf 16443187381) (lf 121510733439179) (lf 3408201)) (node (node (lf 792713258540826760) (lf 90169483231246) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685058205) (lf 15638257831) (lf 702640711203520528)) (node (node (lf 104464276177038) (lf 108862657576996) (lf 104464276177038) (lf 104464276177038)) (lf 972891882211819656) (lf 140204310323383) (lf 1080950779504255006)) (node (node (lf 12483674284) (lf 129756465823826) (lf 12483674284) (lf 12483674284)) (lf 1728595) (lf 3547567) (lf 963880277192015907))) (node (node (node (lf 5033271307) (lf 127552476479496) (lf 5033271307) (lf 5033271307)) (lf 16577454263) (lf 14832853197) (lf 3293523)) (node (node (lf 47830836387863) (lf 9076707889463073259534) (lf 47830836387863) (lf 47830836387863)) (lf 17114325179) (lf 9150634525732254580904) (lf 1134986279256350736)) (node (node (lf 810742502202318980) (lf 9224317882944665042980) (lf 810742502202318980) (lf 810742502202318980)) (lf 130306155323595) (lf 1121531563521933496) (lf 1134999473396146216)) (node (node (lf 15906349229) (lf 135256305746036) (lf 15906349229) (lf 15906349229)) (lf 120960776315090) (lf 3293463) (lf 963883575726948419))) (node (node (node (lf 112711552835717) (lf 135249057988616) (lf 112711552835717) (lf 112711552835717)) (lf 12416639145) (lf 14967070927) (lf 3309923)) (node (node (lf 1253401) (lf 9076536757075279380502) (lf 1253401) (lf 1253401)) (lf 581699) (lf 1135039063399366828) (lf 1143997876692082712)) (node (node (lf 1035927981531660455) (lf 7748542329347709157414) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 114912858300559) (lf 68727732084845) (lf 900815587818102830)) (node (node (lf 3288719401) (lf 129755928952906) (lf 3288719401) (lf 3288719401)) (lf 122609976631447) (lf 3309863) (lf 1144031961552699427)))) (node (node (node (node (lf 11208302727) (lf 6715371534432717832222) (lf 11208302727) (lf 11208302727)) (lf 12282405011) (lf 16711885013) (lf 3375425)) (node (node (lf 927837191354318991) (lf 137448349712396) (lf 927837191354318991) (lf 927837191354318991)) (lf 8389107771) (lf 1876163) (lf 3187075)) (node (node (lf 1286173) (lf 127553416003606) (lf 1286173) (lf 1286173)) (lf 1646665) (lf 1135043461982617780) (lf 819741997224189982)) (node (node (lf 97318121808009) (lf 1622086) (lf 97318121808009) (lf 97318121808009)) (lf 5436416017) (lf 3162371) (lf 1135006070465789987))) (node (node (node (lf 92918464454789) (lf 6125057697579801018376) (lf 92918464454789) (lf 92918464454789)) (lf 134702591025317) (lf 138003407855819) (lf 3195211)) (node (node (lf 1237139) (lf 7453232281387094294542) (lf 1237139) (lf 1237139)) (lf 16980091037) (lf 1108013067185733798) (lf 783705504496336912)) (node (node (lf 999903581552427150) (lf 129753378816036) (lf 999903581552427150) (lf 999903581552427150)) (lf 1663051) (lf 1144050661371592886) (lf 1134993975838007326)) (node (node (lf 1417261) (lf 137453047332946) (lf 1417261) (lf 1417261)) (lf 1522266157846519874) (lf 3244301) (lf 1135017065582231619))) (node (node (node (lf 1155085) (lf 135249057988616) (lf 1155085) (lf 1155085)) (lf 105015642742935) (lf 16980353237) (lf 3424599)) (node (node (lf 1252047977422454807) (lf 129751902421006) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 12819226783) (lf 7315742795) (lf 774702703288090648)) (node (node (lf 1026919682631049348) (lf 9224471005331995918372) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 130305886871693) (lf 2056315) (lf 918828887084392492)) (node (node (lf 8707709976289488437388) (lf 8560199086184591867974) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1761367) (lf 3277083) (lf 1135020364117164099))) (node (node (node (lf 918828891648401540) (lf 82472767504396) (lf 918828891648401540) (lf 918828891648401540)) (lf 12416622745) (lf 17114587351) (lf 3285391)) (node (node (lf 119307280507017) (lf 108861718052886) (lf 119307280507017) (lf 119307280507017)) (lf 1663171) (lf 1657386792527724592) (lf 837755297094647836)) (node (node (lf 1384489) (lf 9224281855247157641254) (lf 1384489) (lf 1384489)) (lf 122609439694991) (lf 139105067245805) (lf 927837185984978990)) (node (node (lf 3288702993) (lf 137452510462026) (lf 3288702993) (lf 3288702993)) (lf 135804653068439) (lf 3457321) (lf 1144034160575987747))))) (node (node (node (node (node (lf 1204357) (lf 1144046255204073539) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 9076843034835289964626) (lf 11879702701) (lf 11879702701)) (lf 9076798002144061472918) (lf 3408175)) (node (node (lf 43432789811215) (lf 7453232280287582666764) (lf 43432789811215) (lf 43432789811215)) (lf 9150418326558640242840) (lf 1585318752055656528) (lf 3277173)) (node (node (lf 118759605084296) (lf 1228822) (lf 118759605084296) (lf 118759605084296)) (lf 1468220762355195970) (lf 132506722107568) (lf 954848888546943004)) (node (node (lf 89462576903014139050622984) (lf 127554489745446) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 999913480378728590) (lf 1139548160517701820) (lf 1080959575597277230))) (node (node (node (lf 11208417415) (lf 7896161313535881281566) (lf 11208417415) (lf 11208417415)) (lf 12215287954) (lf 9150562459341049888920) (lf 3522881)) (node (node (lf 10035389090457605750796) (lf 137448349712396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8389107757) (lf 15638241445) (lf 3416479)) (node (node (lf 14765490333) (lf 91270471270436) (lf 14765490333) (lf 14765490333)) (lf 128107132035271) (lf 69827109511223) (lf 927828389891694622)) (node (node (lf 128105521160329) (lf 127556905664586) (lf 128105521160329) (lf 128105521160329)) (lf 14027448465) (lf 3260675) (lf 1116992771199516707))) (node (node (node (lf 7379382255801213173892) (lf 91268592222216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11437512784544570728486) (lf 1126021967331868874) (lf 3359055)) (node (node (lf 5704687641) (lf 127552879132686) (lf 5704687641) (lf 5704687641)) (lf 8523341879) (lf 66527500509225) (lf 927820693310300176)) (node (node (lf 1315075283132653602) (lf 7748524313849688014884) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 981897982156300482) (lf 13872496543862660726840) (lf 918826688060915747)) (node (node (lf 11879686309) (lf 137454523727976) (lf 11879686309) (lf 11879686309)) (lf 963886882651390098) (lf 3522833) (lf 1080976068271767619))) (node (node (node (lf 9887652997286160605194) (lf 8560235080896750436360) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 3825655833) (lf 1826911) (lf 3473761)) (node (node (lf 118209782210711) (lf 90170020102166) (lf 118209782210711) (lf 118209782210711)) (lf 1564857) (lf 68727060930605) (lf 954846689523687448)) (node (node (lf 100617059377319) (lf 127554489745446) (lf 100617059377319) (lf 100617059377319)) (lf 1062970472097464460) (lf 13946297033705294348346) (lf 981879282806915107)) (node (node (lf 11879702671) (lf 137452242026566) (lf 11879702671) (lf 11879702671)) (lf 103366625961301253300994070) (lf 3195173) (lf 981901280086278228)))) (node (node (node (node (lf 106662426886276) (lf 1144052852273938499) (lf 106662426886276) (lf 106662426886276)) (node (lf 11879686313) (lf 137454792163436) (lf 11879686313) (lf 11879686313)) (lf 5973385289) (lf 3391797)) (node (node (lf 9961593105864873598986) (lf 9224119711366920847372) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 16845873339) (lf 1810649) (lf 3277175)) (node (node (lf 6107144203) (lf 108861718052886) (lf 6107144203) (lf 6107144203)) (lf 118211393151111) (lf 68727329169461) (lf 1116978477548462108)) (node (node (lf 101716168335525) (lf 135251071254566) (lf 101716168335525) (lf 101716168335525)) (lf 5436465225) (lf 1720444884563509310) (lf 1144009971319988270))) (node (node (node (lf 1122313) (lf 76974940848136) (lf 1122313) (lf 1122313)) (lf 7852171301) (lf 6107586635) (lf 3260743)) (node (node (lf 97316511015049) (lf 6125057700878335901710) (lf 97316511015049) (lf 97316511015049)) (lf 12685107357) (lf 1099008067021611172) (lf 119859854393379)) (node (node (lf 2080563215) (lf 91270471270436) (lf 2080563215) (lf 2080563215)) (lf 128106595147913) (lf 1684415537855774774) (lf 963857187447791646)) (node (node (lf 8560118009301034107016) (lf 135253487173706) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 16174948553) (lf 3350935) (lf 981886979388424227))) (node (node (node (lf 7379454317793767399556) (lf 108860778528776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 101717107859607) (lf 6241755165) (lf 3195219)) (node (node (lf 151738242203676) (lf 108861181181966) (lf 151738242203676) (lf 151738242203676)) (lf 12819325111) (lf 128108474212521) (lf 963849490866135056)) (node (node (lf 95119098552453) (lf 9002920925262728740900) (lf 95119098552453) (lf 95119098552453)) (lf 1679437) (lf 136905775325369) (lf 981891932425502760)) (node (node (lf 11611185293) (lf 1998964) (lf 11611185293) (lf 11611185293)) (lf 12544308438262711230546) (lf 3326229) (lf 1144026463994478627))) (node (node (node (lf 95118293082253) (lf 9224416946743304585224) (lf 95118293082253) (lf 95118293082253)) (lf 8120639529) (lf 8523604047) (lf 3195235)) (node (node (lf 7896026202252887867526) (lf 8707601875600417259542) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515697) (lf 132507057627309) (lf 1080947480969371672)) (node (node (lf 127005875364007) (lf 135251071254566) (lf 127005875364007) (lf 127005875364007)) (lf 12322848423588720623686) (lf 139654890217658) (lf 1135001672419213347)) (node (node (lf 855780697969049742) (lf 127556905664586) (lf 855780697969049742) (lf 855780697969049742)) (lf 119311441748119) (lf 3162407) (lf 1144030862041055299)))) (node (node (node (node (lf 90169349832837) (lf 7822230218754297856024) (lf 90169349832837) (lf 90169349832837)) (lf 16174686377) (lf 16711885015) (lf 3473719)) (node (node (lf 783713206245908614) (lf 129751768203276) (lf 783713206245908614) (lf 783713206245908614)) (lf 2056379) (lf 876579) (lf 3424633)) (node (node (lf 1270064574955225098) (lf 9224281846451064619030) (lf 1270064574955225098) (lf 1270064574955225098)) (lf 8486430125394151096454) (lf 136905641074869) (lf 783713199668355102)) (node (node (lf 101716168335497) (lf 115462009143366) (lf 101716168335497) (lf 101716168335497)) (lf 7583965261) (lf 1148555360443547838) (lf 981883680853491747))) (node (node (node (lf 40134926082057) (lf 82472499068936) (lf 40134926082057) (lf 40134926082057)) (lf 12685058213) (lf 138003542139083) (lf 3424585)) (node (node (lf 936845489248256140) (lf 9002749776382260445198) (lf 936845489248256140) (lf 936845489248256140)) (lf 16980091061) (lf 16577781959) (lf 711647908310794256)) (node (node (lf 122056462221454) (lf 111061680865316) (lf 122056462221454) (lf 122056462221454)) (lf 1044949476249747592) (lf 140204310192311) (lf 1116979577059827742)) (node (node (lf 1425580) (lf 1720402) (lf 1425580) (lf 1425580)) (lf 12470404365078758056002) (lf 3178761) (lf 981894675969933347))) (node (node (node (lf 122891) (lf 129751499767816) (lf 122891) (lf 122891)) (lf 12282290327) (lf 16980353243) (lf 3342675)) (node (node (lf 47832447000599) (lf 115458251046926) (lf 47832447000599) (lf 47832447000599)) (lf 12819292335) (lf 9150666052579047833768) (lf 1143993478645309456)) (node (node (lf 1026919682631073957) (lf 129753378816036) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 114912724082829) (lf 1121531563521802424) (lf 1144006672785104936)) (node (node (lf 15906218125) (lf 137455329034356) (lf 15906218125) (lf 15906218125)) (lf 134154915848402) (lf 3522841) (lf 981897974504865827))) (node (node (node (lf 112711552966797) (lf 137448081276936) (lf 112711552966797) (lf 112711552966797)) (lf 12416639129) (lf 17114587355) (lf 3342691)) (node (node (lf 1677910025) (lf 9224110709665224228886) (lf 1677910025) (lf 1677910025)) (lf 614467) (lf 1080994217999302828) (lf 711654505380560924)) (node (node (lf 1035923583082487942) (lf 8707773021182350671910) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 114912858267791) (lf 68727732019293) (lf 918829986595848227)) (node (node (lf 3288719377) (lf 9003074068540780544074) (lf 3288719377) (lf 3288719377)) (lf 135804116164807) (lf 3326247) (lf 1080983764853276707)))) (node (node (node (node (lf 13355786375) (lf 7895963155152276619294) (lf 13355786375) (lf 13355786375)) (lf 12550840467) (lf 14564368537) (lf 3408193)) (node (node (lf 927837191354310790) (lf 8560199054298754662412) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074925) (lf 1892547) (lf 3219847)) (node (node (lf 237581) (lf 129752439291926) (lf 237581) (lf 237581)) (lf 57729259986953) (lf 1117027413064843444) (lf 837756396002107422)) (node (node (lf 128104984289445) (lf 134153707094086) (lf 128104984289445) (lf 128104984289445)) (lf 7583965201) (lf 3195139) (lf 954863182198259747))) (node (node (node (lf 110510650499205) (lf 90169080578056) (lf 110510650499205) (lf 110510650499205)) (lf 1098981675520925860) (lf 999920078253867210) (lf 3244363)) (node (node (lf 14161207443) (lf 91268994875406) (lf 14161207443) (lf 14161207443)) (lf 4228341815) (lf 1908841) (lf 837748700024881168)) (node (node (lf 303139) (lf 1343524) (lf 303139) (lf 303139)) (lf 99740291179273090748661770) (lf 1117028512710705334) (lf 1144001175226703902)) (node (node (lf 59926403915789) (lf 129757942218856) (lf 59926403915789) (lf 59926403915789)) (lf 120410953392339) (lf 3162383) (lf 1144024264971190339))) (node (node (node (lf 24740957921293) (lf 137448081276936) (lf 24740957921293) (lf 24740957921293)) (lf 9076653869361651826838) (lf 14832803997) (lf 3473751)) (node (node (lf 1252047979033067543) (lf 134149948997646) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 17114325167) (lf 8255266891) (lf 783709902542848024)) (node (node (lf 1368103) (lf 9224480012531250675748) (lf 1368103) (lf 1368103)) (lf 130306960629901) (lf 69827377979483) (lf 927836086473162787)) (node (node (lf 1433647) (lf 111063962566726) (lf 1433647) (lf 1433647)) (lf 65426781003847) (lf 3293467) (lf 1144027563506122787))) (node (node (node (lf 918828892453732493) (lf 7748308127873434304524) (lf 918828892453732493) (lf 918828892453732493)) (lf 16711622837) (lf 14967038111) (lf 3375473)) (node (node (lf 101165338640520) (lf 111060741341206) (lf 101165338640520) (lf 101165338640520)) (lf 1728707) (lf 1657386792259289136) (lf 900805692213452828)) (node (node (lf 22542605918217) (lf 8707809049979369701414) (lf 22542605918217) (lf 22542605918217)) (lf 122609439662223) (lf 139105067245757) (lf 963865983540641827)) (node (node (lf 7583703085) (lf 9224471026222716846154) (lf 7583703085) (lf 7583703085)) (lf 9076798002144061571270) (lf 3391789) (lf 1144034160575987779))))))
set_option maxRecDepth 524288 in
private def p18608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x740bb4adf84f2156256ec45308852b6e106850495b300ac0bd4ad785ba04ea021c0430502041a56ac41b08260c4a269c20b0175084e25381a5065e134c0ac831704262a8a569c24302c52b46241813a959f04e404f4acd85662b2e10382f0956315cc2b7845715612b261a88884958f084c2824a9d87c62a72562c3df060d2b0e1d28316958302f44834abf8476089a55ec6990cc52aee11e860e95730eb454244d3894e069419784d2956f12cc18b4ab58ae215bc16d8a82956715cc2b682b10b112ac615b8588955f09e42ab4aad818208a2555c5710b120b942cd4aa9945a2a6a127c4b50332093c0bc4aa7885e19c2552c3ab0a092a8e1d2850495430f341dc4a9f894a1282346c42f0d192a7612180e0953705fc0a3468f84862852171c5e305c514be347852e8c7b18f41a14a99882e155a54bc429077919f633e8498952b03dc549c0df0ba628f253ec23d031e183a52ac3ad017119de1b686768d4f0f7c1f188e88d3b06140a3469987ba0dac18d468d868618fc33146878caa17aa342c0bd0d03095c115467d8caa0ee233ac59f14320c1a19fc351067d19ae05e822a8cd308b40a54663885e0ef22c5c36d061114be29783bd0b1610a42b94323872a0c8a325c27b14a9051e09f8146860f0bd41834149827e052219fc2f7067d0d0617b834086870bdc1a1463b8cd2192a30dc6690c75178e33485e28007186c00145cf8c36173a2dcc61b0b71177e33185de8bab198c2ea45cd8cc61732322c6810c89182e340860a8c031a04300465d8d32197231bc6990c6d185634c86148c331a9c30c46678cfa1a1a2eec67d0bb9172e33e85ca8b7b1a342de46658d3a1a1224cc6750931121e33584868c4b199c24346238cca121a171c62505c516b631182e2800716b400143b985f20ee21dec2f90779058e0a0816282c305040b0430985ea0c22530c47f14f90e0e23a83828af30bfc2bc4a5f827e297a52ec02914c11aa620d86a8948f09ec52e4629802a291a1a4c2fd06910f1e17f83c6878b0bfc1e243c385fe0f0a18cc2fb06310c5617d8314862f0bec18b43c985fe0f221e5c2ff07950d1e17e834686970bf41a54077857201da310c2e30c4217ee34c85fa8c3b1874171462785c618a43134a33804a0c6a355c0ad00f90e2e0a08a32870b0e2c24683848c0b1aac3024a919432179a547c1bd03712a360f58023013d28760138a1c9517075c0dc4a89804e03ca543c075001d298e0f5802302f5286e17e84a0860b286c18245e5827e1792027c057009d15162a2852c8d1f19f4347414b827e052a350c67d0d41291617a83048bcb052c24c8a630bc918b617a862d1429059617a814102c9287612b80f28cef0bd450e45f18be2058a2e1c6770931168e0a08a44809f04bc04780030b46170a026c04f000a0132542c211016d2a0e23b859a86730ecc10c80b8866f0cdc249833895030af42c3438387420e0a53fc3a908aa125253ec0e3027929ee1d880b694df03cc076801b04fa041a2bcc0c107950aa6154857886cb122424683648bef0bbc1738a6e8647103c1914115800617dc08a46a580361a9253cc1eb0375171633485c494ef08141cf80a694eb06f40404a73894a29aa266c4cd094129c6259833a94df12ec0f7434d85f60dec1a64a6d894e29ae25884a08bfb1a042fe46118d561842534c023001d178635585e08cdb12b428d460f895a056a2e3c0c1001d16d62da85c68b6316c4307823089b319b424c44d789b2126c26b46398d0218e2533c015001d29960098a1e8d4b02f400746958052003a2bdc4a50a31152615484510a9215ec34a86a70d49175e2da85d694c71a743364653895613d22d3c0030ca619f42d345b78d3a16da0b2c5f102c929861fc831a94bf08bc0a54a5d841e05340d4431b85f60c6a354c3a906691a5e157861f859e0bc21c1c345070517fe30f82e2835f05340d745b38b661a5a094c6a70bfd01de23180770251196635386588d3f180434086a88bb317642e8c69f0ba1296e353860e94b310842ac45db8d1a176a149c29304a208aa52bc4a309412956159820f05e1294e20d83a9067529462308588820b108c0824a4f85a604d231fc63f0ca129360ef8a4894970bf41a64a49852e06ea189c2fb0625163e237858e948f073c03c46478cfe1aac323467b8d3a19ea522c5f102c119be3378498948717cc2e9c67d0ba518c63318630948328b42f745f78b46176a2d7c5af0bed18b62fb83090b5e18ca2d0c5a105ea18b41844a3b85f228ea51fc12f0236023c2ec85c18d3e170251ec5a7000528ee18483bd147318b434f864e8c7f1a3431f459d8b3a000a2f6c5af0bd90eee17c83ba9443000c510814a8b931a742e44a3780a6047c08c46558cc61952339c499077619cc51ac67d0ca517c624c85f10d3e19ba519c18102c528c608f80ce945f19cc24c4a2d8d3a17922ddc69d0b75168e34685a2945702b400c809a8ce319c41a14a29804a003a2d2c3410c7e1694513c5a3000519c6338863e8c7b286431e4a25818208aa2d5c4990cea16a62d585a90005288e05e8021001d28862f2869d0b3901a602d81bf06a2047c0344a1f8032003a50ec309143718b42d0859f8b3e000a50cc69f0c5919c62d286710931285e34f85f0942b05040b244ff897214ea1dbc2f9076d0e6e1cd8203098a13fa509c1670355) (ReplayFast.packedGroup 6 0xbac1768a128b67115c2c2456b8ad6121e23b8598806700cc1ce85b3090d308e0e881b4984328c42e4859c983f0dac3384c1d83a206e260dc3f7079519761ae834a8b6b13742d545b38b6a16ca311c5890ae116ce08f80aa87d3188c32e83e88a8f09c420885b30a8d0b8e069826705c604ca60cc3df1541305e004843d16620f0c22d8c15979a1252609c20703b9304622c8126981f0f344a04b3f88b22cfa606c0bd090604e417282e705b20b4c11f82248b4f169c1dd4c0b851a06e208bc5db022d302613e841f020d301e0f5817681cf039c23f8138980b09fc28b855a9807084405d4c0180ae000a5ffc14100051a3602d868c97fb0c641d1831a89c704fc52f822f0932138c2894bfb86962fe61d08a4a97ef15f42b84a618b0a0ac411b8aac81c7298420c80e305ce040a5fac64306852fce242859697e308ec2904ba983da079c1784a718916123418d8a7106292dbe2558ba88c1f0b3c0ae8b6f0c1d2fbe0dd857303da166a5a5c3a1165a0f2c5a583c897db172c2f44beb8022287a5f4c57d17cf15c42b782df15052f961268be3846a0892339c2f90ce516862d0864e97c30c2451c83b697bf08ec3074b2783be2c9a5eec1ef14910ffe07480ed00520ffa5edc02506f602625dbc3a7176d2f6613d827302f12f5e21883bc97ab11640954409865e007c18b44058812122c20243998732112c3114bd384ea08240b381ac97a3006c0794bcf85ee26525b5c0c116d608ac1faca4f05a604ec1fa8bce96d7030416c8b6b02762f3e23c83ca979b106c2098318979712ec0158445088611d41f9831a83b7116422041d983b2076c1784ac386f60d221d7c3af1586141a5e4c4b909410976013825d02f52f1e1f083b8978b0d2c1d38bc388ea0e225e0c3ab15b529ee232812686cf00740098a7b04fa09dc1b3815a9607073c0dc4a7b808a29ec5814bbf8b06162424484570b3615ca5dec4610b0d1dee170848502751c5e22b85868d771aec39387170d6d1aee3bd86bb01161b1a3bdc0850e2e1dea0c9c1e50362064a5ddc1b9037607340e38b9383d20bc20c9c193094e06dc0dc8b9301e207a41398baa9773073c5dc42138966129c00981a5003e05640e882128fbf1f7c2cc4bb9836e06e45978b04900711844014bb78416024c05b45658ac215943fd4bb5839e07441b44bb389120da23efc2df05aa06ea36bc7df0e7e021c36b4b5d85ae2d723f9c2df0fe5200e59988030b0d2ec61a48a4b062e0c6c5bcc47316f12ebe13a8156975b074425584fa974711fc56b47178112021c38b4b9b965e07ba582c015039e2c145cd8ba302b92eae15582f0975300145d2c1b9036e05640ae8b9f05562e925d1c2ab17452e9e0dc81b7174b0b445d1c20905e12e86231812a973f057413d8158973b004c0d0815a9737073c00a8b0504f605725ccc47f02752d4e0158b52875f0ebc2834b95802606445ca4b978aea1dbc388805f0da92e560ac82b302b52e4e0c984b502b200140bc4b9180560c6a405c1cd0371200e15881b88f8b0aac0dc4367893605e21b1c36709220d8a3b5c76b0f8a1d6c27387ca8ed71dac27484e50edd1dae3b584eb10051fce240859a8f4f1e9c3f9852b10152e3e00e819702e52b6625d8ad8807703dc01d40438846010a5c6c16b036e2e145af821105e12e2e1ef868c971312d454f4b87887a0f2a5c2c1bb055a06da5c1c4810b312e0615c81b896ff04fc0a0803104da1886310818696fb0ecc10c8b7b816e2bbc2824b79882a29fa5bbc28f03711cee39d85610e7d2dd60eb8a8b00fe2dce157812696db12ec0158b6c96e306dc1678b6f84ea2d8a5b6c17704ea06ec1678b6596ca06ea5b5c2d901ce11fc09e4b6983d206ca5b3c1e903752d960db8b63841e0ab41784b618776173e2e7865696bf05cc5aec2cf03752d6e0e381b696b3008c0f580968d87017c3614b5787c228ea554c17f02c22aa42f744f589ea13dc15b84610b092d561d2820d0a0d2d4e25d831696a313d45a7c3ab0a0d2d3623f81369697104c5a4c47b09292d1e169847902712d1626f8433068519c617b8670968708ec1124b41815a0044355807b167f0ae40934b3d8176082c0db4b3b8a662aba59cc4170ab12cde05f83fb078d14de23e82db0a6e165a59ac1bb036e0ab410881dc96670aec2798586899f086405d4425884a040a266c4cf099903c6253815681db03b400480f0966310f41a54b2f836e0b440dc4b2d88aa116c1e44b2b842202e234cc5c10ba2023c34c80e081fb004401080fd163514062838501041a072c0db4b2986d60d22593c28903752c962148a4a964701442d44b21802a020258fc513077619543444b1d845a2c3258dc0ad008d17c60a085f096330fe41e546ab80221aaa58bc05b068516ce2d98622962b00ac0bc4b1383be06da588c12d03be027a587c02702ed17660978057023617640704b0d945a052a585c01d001d28fe02b8a3e961301142678046960f00ac18c4b05839e00540ac4b03803a004c0c8804a95ff004c57f4b018302058257fc19102b12bf6117814895f706040a38a419482058257cc2f70b492bde25484a095eb09041168226952f2a5c5254af3807e0262578c0570b512bbe0eb81b695db12ac2504153800e054c1144aeb828e2ba62f38a1702c52b9e52285b98b7218ca572c19115c12b8e1ae834895c3)) (q (ReplayFast.packedGroup 6 0x2f4464811d060a0d7c08484a509520cdc080803b025a20dc09f82f51206241402d8185063e13742d483d90bd619e4264869c825b02f425283b9007723fc428803b134d040649b88e707c20bd441f80f712760c7c33a86e102021ed2084c12d02120ee408480bd027e0bd458d8908877304fc1b0c3e105ea315a084c0bd11fe042455389ac80770c7c01d85b9195904261f0813f05ea219411783cd0b9e2f1c07a864f0c9a195c2e885c9145a199400180cf15fa297c288810902fa06f42a180e1037206dc120821f050e309a096c0bd0182211409688f101ee0f8417a83d7181e0edc37387e302031064080412d85ea23ac4a783e101ee0f341dc864f0c9a195c2e885c901ba032c0968109151a2ffc495435f97c21224246848b16820d7c19984a306c10d7e0568009000e0d7a182c11d017a03041b5830509e212942548c99196a214c4d98a13120113c6182836b023a030465a89a5027e0bd4060805b18aa16a432185eb08a226e44de84f114bd284e18f8ae7007513c60de8381852e06e215acc0d023a0ad464c4305996213c409f836b05ea047405e8a13094a32646548381120623fc18f805b06090e0651d8381134d32a641b838110a1284e278836b023a326450945a7885e016c2d34a3b807616e442b438187c20e02509c13f05ea02f45098a3b121230ce47f8b1b885e016c1e685a6947704fc17a8a3b154f03dc2e74a3b939626b426e805b154d173e1e6822f178e173c0664a13906e04fc17a83e110a2216c1e683b689e30dac08e80bd11ce0f8449b8381885e28ea1afcb1b1866012215ac4a3023a02f40048007015a025c1c084f106be328403c82eb056a2dcc1128a1319510e061c08b409963001c0eb8a8b15de0a340498ca099330e0464c8b40870312242488380995332a402249e38182278a04cc0090131047608e8c51818226da504c4db1411310629f853904aa2e0a08ec11d133902660568be108f202622d0c25914c5047608e85a1127d2f860048cb080770c7c0c2803a90af0f8418445a1895202f42d08907149610a417c813f07c20ef451a8a2f13920d2452584db1972274a2d0c36b06fa02f448383e1147610a421889d3052e32cc5f7411d933a24fc08e80bd0b4231041b584af121219741f08c508b4302f41e684af06ba2f84483411d8b42292c21484a305f202f400389cf045e0f341dd864d0caa17245168665019e033452f84e3023a06f4482807901ee02b442b4cb9887632e22d0c0bd139e0dac1e6890707c216845e34cb9817a002465bc297149207b40dc813900e6026265ac0c112a132ce5bb829714922f945d44cb1815a28ac657c09905ba04e25f0c3e117c12ad65df8ab4876f10bc62a8657076d132627484c8995b0f841834c45988a2922655c29105e132a607f810308460122653c41307a932960e98c0a994712242478400994301e403e8463024d327e0e481b898db11d456e419b805610240cd8ae102f22cec6364c9d87f20c6264dcc43092a0dcc1a44c9987420d8264bc29104560b5c0dd4c9594960d2423984550881324e1bc8c4294ab01e452a80808ab709fc2ad4c9188260f6a647c34908ea1102646c25902e9322e24d8009043e2f640dc82b3047d322624883888f8b0acc3e24c6b852231aa2b3c5750acd321e1398a2495232a445224c8585ae2b32621c3571885320e1bc83f314e132061678c8098fb126c63e4c8185a22b6263dc56918f531fe1588a7a98fb0fac5e683c698f70ac42c2454587ca15125a4ca4b17f62d2263cc48909160f6a63bc49109260f6a639c479026d31be1e38c6f079531b61858c6d18e531d610580b898e70c2c55184d698e330f42bc8c6f88a60f6a636c20d09ad31ae1468c6b03ca0bc2635c28d036e31a60e482f098cb03046324c67885e0d02632c259044d318e12b844698c3082c0f745a3827e170c2f6817f1536311c2d14c5f8182089a21bc43706950fc6014832b07e20c6262ec5eb0291316e1ae8ae30cba11d41c48491074e2dd262cc45308b60d2a62bcc550cae198a62ac05b0005314e14b8a8a98a310a451d4c4f86122a5e1b58a96989b0a5c5564c4b80221a925f0c34b069210a41b58be0989305fc54d8161188f06f45894c25887a2cc45a5cb4b149516962298494865f007c197831887b310bc02d85a487af0f6424783d68ceb016c33a45e98bd2144a333cc250b8517a633385e8988b077c5804b7783a62dda621c35b0929310657184ae94eb047453a467d85f219f233bc0590ced30e62558c3886cf06441b34b8b80b62e2a307c4ad0c1d2c161688b04987f04fc2d44c2585ea2ffa5afc1e916bd2cf66018b3c96db2db456c4c0783ca2d6a58dc01116352fc60118c0696df12b45f84b4583a22dba58cc0bf1631114602d8b44855311441544c05817a30922b5c2d50ad5039e16c80e697e710746024b9189762e42204c4b308110b861708bf2960f12ec5834bcf85ea2f3a59dc4171675133e1d984ce987b03041e34425850a1092599c4611665093e013824e950311945404c3b88520f741e54c3983a2055c0ae8007002606dc5e98226986f05e40bd818f031a2e4a61ac28d046e0892619c281020530c61d380b6985f0aec616c45d0b0d30ae17d84bb094130a6155823e984f0a345d44447817a089a222c44709121112339c3cd0ce5309612d82269427) (ReplayFast.packedGroup 6 0xd9e17783668d1312ac55343f189660fc2197c4b3065d012600880ad00320122271c68909c530fe17e800e94530bec51445a189721682534c18115d506960d2801302b528ce17e8a6890570dec519411d804a0472413c00d14d503f619880fc903720ac40d810b104d2fb65f68a30961b06f45864b95972a064457f81c7187d317625e84a098af07ac5244c47949a285261fcb5f05e1135626a82170a09159e26d8566986712c450d4c2f89160f5260fc431085e278260bc43113c1303626f89de97d3285c5168640855f0abc2d44ba5828204fc4974b8196862f7c16b827504bd095612a8b42962f11f42c94abd885e195c3218abd162d0abe1f185d50caa0aba5b8cbe9037513de0eb835d09ed2c6e1968314961315f42904699825e1a6257dc0f701bd2b9624c86550cc610bc02d8ae4941f016c02b88d093eb27d426f8a0e95e30d2c1ac84948233176c08c4ae587ba307c18d4aa7800e2a3e0e88ba4947710bc4be4a39924a137c48a49ed896e22824ddc5af0bda19024d4c47d0b310abe0658a9c81c3015c09780e11479076e02b812f055e28f2089c72b0f5a044c08587e503b61c1a070c5d301c1251626d89fc9253073c0ae49198a9614e2488c51f185e146a482cb9515ca064457f817902b6081c16b890197b20bc2475cbd91599239e16a859a91a707ac5b648cf84fe2ce2462c1411289228600684a0878731641e145038a06071c10681b6913f030448c48978182246a43cc0c112211f8e07b80cc8dc313744bc4693815a32821bbc37f06ee1252328c00909360c6c5fe8379182d19060c086e08b7b014c43c45458702151452445b5870229244698545837a077c57d43d98bea058a1afc12f0e550d0e24d80090239066e0cd832e855f177408d41619496324c1a5411d86f62ec2088ca4b008e0d22065c1110779019e01c84f1119d011e1a28b5316f22e4201ccac118a200e425589c9076a00e425683d707c203440b08301008e0f345c084dd0cfa1f8c651842f0fca11cc21f4047925200e201dc05b18cd00e601c803b017a239a01cc03b196a00ec15781610602002400383e106be2c6c606805b085e2d5c08e866306da0c7418f86510c9a00e441f85bd0bb6172444b83cd023e28dc065828901ea011c0508a8f00cd00ee01d8343077303044804343807604fc157816105ea02f46198904807704fc15782f50936002401d8343018228ec1dc84a31366016c62a859d0d2628b457e817d030225940bc824104b215144dd43b9855e0d0c06089b486870ee401dc16100760d0606089a4807704fc157816100760d0451c86570caa19d43da88c512c50d064d484a9135900ee0b082af027e0c0417a89ed0a120f3444f8a39154e128c32b803b11410abe0b083010b6a030405e83d9161223ac21784dd00b60abc1a1834106da0d4401c887c855f190451a82af11070f341dd43d98b6a03044a881610b6a030405e8b710602137421783e100b618f401c83e109ba138418082f506c6220c1a8811f07b21f04578870096e316d45b84bf580b60db433a8bf4913f04fc0b0830105ea27c41e68a39154e195c01d889e937f0b4c09c48ff817a23fa01dc675007518f61b6863d0b1516d65c0813f0b691aae1a786aa86bf0d7c25389be984324fc25589c8981b26a425589368c8b19143124905920a12a448448c589e223125e3c2f506da013a5c0c1611355196e31c865a93ef0db434649ed93da128c25289f693db27b425489f08b6b016c2da4b7182c225322dac2f50b6905860608160912f220c2558896963724f42548940923302f448c4b09817a23b2574c05311252b9e657809a82c305844db49a7825e269a51dc9b5095226e243fc0c1017a21fa2dbc48302710abe47384ad1211058605e890715ce058451d83b515d216dc1eb82ae95e3328c09242af855e047c1e6870695d32b9c4e745b787c20bd42db4ae795ce12b449f4ae794760f8417a813f0b6f014c2db4aa780a604fc1178c20855f048c1578b809477058444c49bf86be12ac4df4a39879a2f1a509c43d1495026604c8a4a82c303040b049a787ca0382480c0bd120105860b089b6929f2ba40a4494580ae16aa494c4ad139d058605e816090830bd457846878302052233cc6791396128c4e14679894a12a44df41618d0e2c0c14b8907095619e44e485f5039e06dc0ef8b2f160612b425582f5093608844948a6310820582494c007039e0024110828d194230dc630486589b6274a420c3b507ae136c24c814112da0a341e685750b061faa0b0c00712e205840be821f02a91a1e4838301007224fc1f0813f0d0d1ed60c085eb0bea1b860a38c4716011a1e33a85a68cf30f843188655152e215a33ac2f51801173e05680788b7308b40a445b78006169e3198657189d04761f0811d195913c624d84c983d6298c5f88b7114f10d7e49d84a3127904b615d8586823b28e41de4109845e0f3409641018012001c58440399192047401d8101021212945e78935132a213c05e805b11fa04fc00380f7187e16742f585b71332061434e8039037a02846528ca08213040408e80bd01820422182cc3f18b90ad63438afc825b03345f68afc8213126c5e783d7132e04244ca813f1636267a084cbcf128a303c474884101ee169c0a086e7125203fc1408bf08203047405e835f056a12a464c403b98a2))) (q (q (ReplayFast.packedGroup 6 0x78c39887a300f2017c09f8a250456002405e81ff05e203940bc84bb09720894202827f0fe21fe406c852911e907fe3e2822483c701e40da822b00f206d43d1806300be04fc1468a4f17461dec17880270fe21ff4077852b050a14f44ac41c380f2018c02f81ee836b02f409a40a588ca161203cc063027e050414882dd05ae07a439888af025e19ac472404180c6017c09f814100821b4410281fd0fee1d9c03c81b505ba07a439888af014a021c44087d703ae2a8a0dac0410da208043a6806303fa1d9c0d8807901ca1ebc02f813f0282192c17882b903a61c340da822302ce22bc0528880836b02f409a818b82161cc2072c2eb050209ec37587970186031c38687e5014f117c093407980c6010436882010e9a017c03c82e7031e07ba03cc0410da207f43b382010e9a05340e68063036208143fb8c610449010602f80790fee07fc10187670e9a029c0e6814d039e1e5c05b80b509220104375812b0153030c38640a780c606c4053816703d2192c11240a780be029c05a81a9148e01bc14087970e1a030c37540a7827e050445780630d5e00f435288e5025e1cc416e813480f3017c1d980b700f22a2c282407986721abc02f83b3016e00443528063027e050414682910362293c17887670e6207ec3a6804104ea065c0d086eb0f46034c47240638f06018c0fc81f70fee01e436840638f0602a402f813f0282018c36880e50e6202140f086090bf61854053828d05220bc4130812d0f4609d413b874d0dd600c40c3412d84c20504122824701b2034c29187f10dd60a143fc85270ffa04a623e88e6820b2a042328aef0255029e3c181410152018c36880e50e6202140f0860500be29243d7810b0e1a04a408287fb053a187413080a705e104a615c81b4814f1e0c05480e50e62050403186d1010a07843d7810b0e1a181452482e5014e1e8c33587af020a1fec14e861d04d2099c3fc84250dd504165408465151604aa053c7af0f0602a403186d101ca1cc40428a49027e050416d82510ffa22bc4608c230216029c2b240e58f0602a403186d1037602a402f8141051a0a4452782f102760344130824b09061e8c3eb82450112185c30581e081530b2c16487fd0ef61cc2031c7830282018c0f1407980be0ecc5bd40639492181433f805f0d5e06dc03180b9016e0044577807300de074c35287c30e1a2df43fb86050cfe0e5c27e84e50ff6160c2c38489026e1cc403c8cab02161eba03cc261046a1874150879680c712441c683ad07661f0c3fb84fd09c2139409687fa80bf1abc09f814105d207c417680790f06017c3688219042208543a680a90e6204d4653877b017a04cc24187fd14961f5c1658979117e24bc0f1836d00c625cc00a869481531d9c3c1813f02820b240f1860700c604a402e8aef03820e0415382a50ff6029e540870c80c71fdc3b3813f0c0e181409480630e1a0a9430e81c1038609ac137806509c2139c3cb87f90f861fec28a8a5080c71d9c09f812b08c611943fd876b054e070a02fc0790f060bb40f8814101521d3410782170ece1fdc0538731010a0b240f0860d0b8a29dc02e805f00c61c345d087c281530ba4072813505de0394082817d00f21e0c0f8813f02821cc404282c903c2183430485c50bf60a6c45788310152062c0c38ae1073a12fc13784b90f6e29643fc410580620414375429b80f21e0c0a081f10e62021416481e10c0a0bb40e3876705361e8c132858f0c390a6e3b380790f0605040f88731010a0b240f086050536086c3cb829f04d6187214dc079036503960be80790f060bb40f8813f028204cc14d88af038e1d9c05380e50e610a6e03c8783010a029c3984133804e095c0b940e58b1e0392053c0790f060ba45b5877b02761ff4233848308fe0dc43eb87f1014e1c32072c0d10282021416481e10156183430286eb0bc61874099826508da1e8c07287f080f30ba4103807905361ff41c0859888e3048c386429b85d201e4103820b0da208243a6813b0e620b343b3847101a2180c37580d3154e1e8c14f829b0bf21e5a301c20704161b44104874d0ece0bbc17681f10b1e04142f0826f084a1fe22f0c13f02821882082c02f006a04143db447188e20b34368876705da07c409f81410b1e180c3cb826b0c3a16b42f085fd0c0204cc0c380a30381180e176876703e21b4416680ab0dd6163c17786030e1a049c091848f194200440834603859a04fc02f81c1025217fc132810b0f4617e610d87ae8b1f0a9c152826d8ff629ec38640ab827e0504018826d154e061c14f829b0bf21e5c3d78611043609143d140798916122410586d1041a1fdc1cf82090e9a081c0f282ef05da02ac09386d1027e050431480790022163c41e40ab891612243b3874d05de0bb40f8813f02561c3402f82a50382180c2e280ab005e163e01881070dd50dc624482ed024d029e1c981f1027e050404482cb03c6183430585c50c761ab405383710b1e017c1ef8767038e22c2653c2e90275326610c80b699271ba43d080d30e59319e00480050c1f08ec113860f0451318616b820d05e12d2e5a5834a98ab104c5a44b8d88a60efc653463f84e609e428d403b8cc618fc01d4af7896e2bda171c2c505c505c60b88b8c972b00745ca463d80b218f2328c651170d2dfe17b8c54954f08045bf419b8976066a482c01d1209) (ReplayFast.packedGroup 6 0x302a02fc1bb006204b402f810b027e24fa064c7110fd603243ce4205840a143c285879a840b1eb42b087ec83c704fc49c894307ae250449e8c0f0aea1faa085c10b03d207940e181c105e1070e11982490449042e0e181e3000e003405e868910161c5c085823b095a2d0c5c0851b0a621282085c0c1028207dc4058b0317aa03041eb810a83c708a411b823b03c628945818bd5040705041eb810b03ef25941e6896c82171cac383810b0f59070e0e182290456078e11980a585ae02920e1c68910160e040e381c3046608ec55882df05e1070e05e80c1000e050411282d705e207dc1eb8965117625b447c83cd06bd017e0dd803103d6078c0e1805f10162ea410181ff83fe0892101c0c1000e0504222820102b609d4112420180720d0c4b0405f80be06ea0ffc0bd000e07b40f5880b0d122ea40fb824d156907de5f28b80838706ec0f581c283c707ac11481c3974a202c1198ba88317092c13e80e8827b0f3440d412d837600c423c82dd025a079c0c4805f027a04e20c4c0bd0271059e220815388aa0d2209ec80b05e208cc1258222825b06ec16e81b5006211e409e868103760b740f78207037101be108806f03b903c609f84750d7622d2054c2d90455018e246847518060272020c9710aea25a2018c0a9037600c403180a9101601040a081eb03da2ea4119824d04f209d43cb87f9037207440a98abb177e059a054c063008200c407880a88247301c17840f185220a3412680f0820b025c2db809a81530a441468063006202a4078cba916b60bc2054c29701521e0c07882cb059204b2078c04104ea1d34054878303ea09e43fc826104361e5c14b828d0062020c0a081e1015618143fd861d020a0a8438640a9808209e43fc82770dd6104413a874d04c2086c3cb8297051a018c0d8876701e205540ab8c39002a12b428181230b061fdc38687fb0152130c28685488153139c27487fb177a1f0a031c0631749029656681b880c700c40f581bb006207ac011804104ae092412885a1027e0a3417888f112b2018c0738097042a05c45f84063827e15e43f883e312a10106018813f0f46018c02080a51492317c05485a115b201e40dd81b7088e0a445b184050b2a0a043f887fd0dd614ac06b88f48153018c5d240a580c600c402fc13f028207ac497404180c61e8c018813f028202a40f580410f5e289415f892d014a09ec02f874c814b02a401880918f8a2ea202fc13f028200c40f5822d04fa08d43758931079a2c7c1dd829d0c9a2a9c2e486d1019e02440c5404180620a3414b805f184e06c4130827d046a09ec3b386eb0e9a01040fd86110c3a0a9c15287fb014a1c320c3c291037502a601880a904f606ec1488b6481531e8c3c182c3010604fc0a0874d03ea09940f086090bf618540c38245031209f4054418981a200bc07f80a981ee1baa03cc02302e5018e3d18031010604fc0a08063046e08cc11d8ba90f062924161807903c218242fd861501521d34132818703120914123802f097e034429180ff0aaa1bac3fc80d303c504b60e18730815300c411b8233175205340db407983ea07cc3a6814d0ecd018e3d18031010630d4112829100be01e437580a90c12018c3c18ba903620a0407240638282078403181f105e102a603c86eb0f46089402f82970f2e098c0a08615048e148c0548285025a1fe40f1c7310a4e070e17087fc81531e8c112805f02821e5c1318615048a034403c86eb052230d417881c701ca067407f40798f46089402f82910f2e098c61a80310106050403c8ba905e21e0c0f881c703c21d9c302829f0c3901e63d1822500be1e5c1318031010604fc02086170c26182c52d80630f0606c43b380e5053e0a0c11887f9018614343868c7f0ff5018e177814103c207d40fc81f70e9a1fdc36881a30766141a02fc29705220b1c16287fd0e6212142cc40418522050409682450e62034406b813908fe1fc2018c079006230d401887a300f20104031805f028202a43d782bf038608cc17882dd05be1cc43fe81e30dd6099c06981ff0489078e3d187af057e05040f187f904d2149c12381ff8c221874085829d04d9078e3358424838700c411280a9806201e4031805f052206c4178823301ca063c14086eb00be0a4417880790062018c0d8823301ca0a0c3fc8797052e070c58281230151070e3cb8141095a12ac2c181678ff614344b640e582aa02d60038226806301e4031805f02820b5c0e082f1049208cc13c827704ea1e5c3fc86eb0e9a03943d78297036203c40ab8155187212b400a80130b0602d43fd86d10a1a00c442640e580be018c16b807903820bc412580e50e620b040b341c1851a202a0b3c06305ae01e4020805f05e20984119827904ea1e5c3fc80ab0ff6059c14b81b101e2055c61c84ad0b05059e39887af1606042c38684650255039616b8134815704fc151850d0b6217fa03cc07900be070c055824905e21f1402f8079038602ac12482f100c6059c3a6825904ae01043cb826b026a0a343d782990e620b042ff861902160a2c386855d057a16542b287fc8157070c03c804100c6017c09f87a303c61cc416280e5051a06c41788767025a185c2fe860101561e5c14f81c100ba047c23840ab84c20b1409f814104fa09fc13d86eb0ff21d340698187031202ac01784c30da20ce43fb40e58386)) (q (ReplayFast.packedGroup 6 0x10a40a0819900ca0304596845f164225c4020c433028225dc4438575008106660cc8985086625d20ccc431147505d6000842902820d2c5fd81b9036e0a44178820b03320da42318c5900ca0206040843112e102060a0897f130a2e5c444406581820f2202fc001085205044c984310866260c4bd803381822d2a00ecc5918a900060a08065000225b4019805f05220a3400e803185e2071c5d38166803b00cc00e805f052e0a3401882330102115c2d98717088212b40e88baf18bd0206019803100be0a5c00e8065000208cc0a0808118be09e4336896c81571f2c3c887770f9e1d1c3e48725059a07d40554081828211042298b6f12d90196019812300bd010638887cb00ca1dba000c03300be0a340008031052e00740ba81a10a1216cc5d6808117aa010408f8710800300cc018805f052e00740ba81a1051a14242d98bad01022f5414882890002050424b888f1116159c2ba86a30d361c442ef867b023607f40de81b1038e13b43c582f1059207e413082330f3a0a842d6860b03c2020c0428c310da907f6019803100be0a5c00e817503422eb43b581b703e30e9456d40818062017c14b801d02ea0684019828d039e0054608808083c71d6c3618700834311541a2844280830504020417580be0a44146817505e200c414b801d016e00cc1198c5f049205044b5417582ea017c0198c07038e00c414b828d02820824106820b02ce16cc329819917aa26444c4898d172e22320ccc015194105d65ad803282cf08ec25681568223030459b83fb04b630145e88c0901d902de0b384448067050409f8033125d00de148827b184e2d92019c01d00be0a440188033168e04ec12b81eb00f206dc3258c62806700dc02f8291051a00cc0f58b59016e09240b882f1042a2fc205bc03700662d6454683a709e207ac00e805f052e0a44146803100f2085417881b7171e09ec6018c5f15de110438b84530a42078a01bc05f0ad600c2019c01d00be0a5c148828d051200c409f803703be06c40f282f10492048401985f7005605e45ec819918be0ebc22284410222011c22b836b0ed613e44598a3f11dd00ce02f8291051a00dc0f282f1024209240d8801d052e00c40ba80330882110c17f80c118be08d42d9821906920eb405b80b900222c2a090c249017a009c0c584468067017c148828d006e079417882490362007414b803102ea11040608c5f04fa09ec13f82350b66049c27f81f1078e086463b84950816106c0d086d7027e085c39387150d6e1c8436d86f708de07f4090803284330e241c183a50ed613e412241f1803a00c41df840709260e240d086d70402086416681f10ebe1b1c3a486e3054e2a9a100c72b0db6031437b41f1810e1ac435980c50d95068609f88b482eb0924247849108a611541c48349088a03041e38c5f080e09fc27f403782ea2db401b417580be0a4414680bd04ae009c0748133050209b201bc1a1006e007402f8291051a1004203825918ca12e429d817504fe192c5d341a1803a017c14b8031027e123c249844307120d240db88b504c61aea078c4ef158d00de00e813f04ce09a401b8063074e0e8c58380f1031b04fc396877f0d9e021445a40e5827e03c2031cb6d071100de1348267027e2e440c6401d80be0a5c148828d006204fc244847508ee11e423980370872018c00e8c5f01ca2a345e5826704d2092417881e5031b0994078c8f112b20f944a440e580be00c423a847708f211cc01b843900c62e9200ec05f006211d423b847908e600dc21c8063091a0a4410d80e50362192c5d28a8d02e6007459580f081cb122c018847301ca08d4638803681cb017c018847508ee11e423980370872018c148828d05e206dc0f28ba480c703042458063047631ba031c0c109160a44146814118be018c072827505e2082410a809d0d76063445f40e582ae12b4637406385220a340a081c7039e0744178812306ca093413c898f111a26244bc83510f9e1f2429287c0806f00c423c8475091a017c14b8141088a0d2401b812301ca08cc13581a103e206c40e78c030d76018c45f41f1806e0394018847500be0a5c2228349046609ac0d181a105de09bc091848d09120a340a082271872001c1b48b9f024e080452a40e580be0a5c018844508ea0d2401b826f024611cc23c848b08ce1224148828d02820bc40f881c7036e2e9c1ea820b01ca08ec10f812714de07dc08187630e561c1c37386cb0f3e1f44152808705c509be148828d043609ac13a826d96c62e9a135c48d091209ac2558bb506d200540aa426b891a12245da815682470a441468c0705e20924148828d180e0bc40c782330246126c113800702b5048e1468c3700120a441138233024500de018847308ee2e9401b826984b212e42a0403780622e9423a805f052e1114088813f12a204fc4ac803108f211cc1338475151a04fc01b86a704c9099e05e8a1c84cb04fc39687d30efe022c45a4037806211cc23c847700be0a44146813f0362079417882610492099435383bd0e5a1fd43b287a10c9e0b342938a190f4e09fc14182850f2a1d2c374829f03f617840698037060e23a2132c0bd1511098e0398a8482270f340894247959a0e02122c13f12ad086609f880d0f521bc440480d3043108c645b812f11e5086629388f4842f22d409788f0825b1cec38f410b8576) (ReplayFast.packedGroup 6 0x10401b803114922ea41c0800108520a5c2b8857314960d2c3f9846109e62f942c44037808200c40008429052e15cc01b8081044a0b6c0dc8acb037502060188a49006e00c40008429052e15cc16f8246806f00dc01882e705de2f7203ac13f028224ac217892c80c700c414b8c87189900de0208031000210a414b8573006e07a40f282f1015609245f1822b044a00346458bc90fe6292c0188297144a000409f8937027e10bc49c4041806200042148297021615c201bca49006300dc0188001027e010202fc25104ae04e2020c95b0866253201bc05f000210a4525834b17f602d402081eb14f20df45c281b700c62d6409c8257006e318a031c0730422300c1788249171d010600084291496017c05a8063170612ec25c84b5008215e45fd8031027e0e24245848304ce01d40918559050a02044768953128e030c1f2872c810304fc040843111ed020609f8c930d4e0f844a540758082017c00084291496018c25d8bfb0712120c13384b9006209240b7817101ca0632031c04100be02d40008429149602040318ad104cd018e02f808100ea018a040c2fd09e2128203ac05f016a00042148b831495018e02f80b5000210a45258bfb00ea018c05c82f10492010413481390af200c41c4802b02f20a0c04040b980be00042148a4b17f601d4031804104d202d409c8579069600c414687c5037202e403b8b3303a607541b4845b02260322031c1e500c501d607380010852010402f80b517f60d2c52580310912120c240837d00ea0a340b682f118d607940db81cb06d105b61348249024604f613f8226824710a42bc8081827e020203ac05f01ce06ec03a816d045501d60008429069606e402f81bb03ca122407380b517f60bf400788eb00ea088c12482f103aa0da2073c001085201042bc805f17f6292c004812314f2039c62c8c2f025b30541c441238012000421480410af2017c05a8a4b006204fc146822102f6298c0bc8b8303ca06d413482f105060202073c009000210a4020857900be02d41a58a4b006204fc0dd81b914f2079403b8b3311d606d45c180c904d2039c28e81230226257c4aa895d06f21a9c09e40e785fa02e424580e70aae2abc141817881cf2a7c56f822481732fec17e8389160e10846218af103ba0bac2ac8a9f0aad010602f80b5000210a41a58a4b006211ec00e804100ca002405e818901ce02e40dd81b914f201dc59988eb170603240898417080609641124113827e1474091895502262572091c51d027e04b4102823081cf12e425d8404817300042148a4b00be02d4020800904420a3423d8189017a001c00e8bfb069600c40bd8a6302f207940d882f10502065c05c8ca117420804061c13f042d010602f80b500810206061843111da254c04088b0818704fc4af88f7117202060978080816b0a445b34041800210a41a58041149611ec02f80e7018609fc139827d045602d45c1803709fe04ec1ff84028187017c07380c3000210a41a58041149611ec17881e516da06ec5b2821b026602d420040e781860004214834b0082089c631824904b2101417881e516d9030e14687c5045102d620c8417000210a41a58041149611ec02f822704561f141488b8309fe00dc09d80b5080a2db425d802b03ca240201bc1eb006e01e205ac02701d1020638e87370a4e1cfa02fc031000210a409f8141126610cc218892b006624b2020c065165a3152018c0310466010402f866d050609e405a8aba80bf010401880ab04660004214805f0102039c0ba827502aa001c0dc8b730246030a0bac0e7006202ac040805f008208cc62f81b916e6030e1eb80c281cf00c40558081000210a40a080e70696066406081238796324403240e783a2073c5da8bf906c502ae09181c2810305d402080310466098400084290282017c04081cf030e03041e58aad18be2cb459d8537036209d4073834b0156258c56484331315061e02f8081008200c41198001085205040cc834b18b201dc061c14103ee1fac38387930a1a1fa414280c30dcd02060ba8041000210a40a081a114960d2c62c81b706b6118c0328bb7010105d6020803104660004214814103a212ac5d6815708b60d640c78174808300c411982eb0082160c2c281d10956061c0c78156808300c411982eb0082161c0c38a7d049202d2020c23303a230e40d18166806300c4020828d05220bc40e38c07030e161c2c2823b02ce067c61c4187800210a40a0846108ba0d2c0ba40418062061c020417580ca0662020c80b183a160a018c175177605d40188041091a12240008429028207840cc834b176a06e20f0c0310082000421480c1079611ec525814103c105d6018804100020504146829105e2301c0ba8199000210a463c806482eb00c4148828d05e2301c02f81c702ea06dc10686528063061c14682910061061e0dd84ad0476061c0f182291016001c17881c702b9078e0c3828d03620bc41048166830f0a4416b8b428083000421481410082071c0e682f10522061c5d48ad703d20b5c5128199069601dc5128202808307040f180410ca606dc1068b2f05e1078e60382f105222da2020c0010852050402f8175033203041e580650342104c24a8041075a049c314836283c326442198978808305d40d08127000205045908041131625f4447876b06a20ecc0f141a18002)))) (q (q (q (ReplayFast.packedGroup 6 0x3400482f909da08bc2df8179099a0c5c4f145bf843a1c6c16c8134811f015c097808301a2129424d8009009e023c17c85bf09da28b41178afd02fa05e40bb82d7026a087438d45db85f2176a2f0c009015a112c169c2d3012d177e1428abc8843002402b84208bb7126c00482a888431084118453f85ee016c0fa452180b207d2276c0c11371135624d8009062e126c004831b14962de41a444d189aa1342243c43509290b6e2a584ed0a7e0b6c243446b8a36148420e8ade82f705ec115445988b22dca105c2070416328219ac1bb16ee2ea20e5c3830d5200940e5410788a62f3408341cb891a0cd208bc057022d01d603a81ca887f050c21f430388d60c0a083c02b020d062e05e818a835f09ec0d745c589562a3a200c00d08010fee5a283fa859b0cf4166410b8026042a2e1c01312091656158859489ef115427b447f817e11fa1c1c41b070516e622b8c7a872f02f41cb44e38bd6138a15bc2f5056d16de20b84948b67082c5cd4323881e0c8a2d8c2df05a215ba09dc47905a604ea23bc57108ee15ba2c7c43b149506be10781ae8397163c1c084a90afa146413f82b303960bc414a856f03760b7c56645ad88aa11cc24a45ab858221f22d4c18310aa060442345a5896e0fdc189459f8ad6150662f8579187a160c2a084b117e5101e2398407091e110a16ec2dd010231322cec02917f908e611a823905e116660088a288843015c34c43c3896e0bf41fb84a10ca231041308435078509861fb837906e612dc24a8421083a0c64004848481e30eac07841d980b609820cec2f103b206740aa444b803202b4082414995ea05221a9c44b06a50c0e181838f06dd0d4e1ca8352830720fc49d8183124d10fe2cc843f109516660bf818110d916562b487168a9302fc01382570a92089a02ac0550831163e2548b088b0b10745f98adf044d160e51285678ad614f22b2c2f904010d8e17c83628aab317c2a4c17b144914ee17a81fe8a6f2afc56f81e08a5714fc29d82d5135105ee0d0817b17b2118a294c0c107f200a4079c0f318790b0602982c080fb10cc132407b80f62cfc03e451586ea0d22049c3a70125144e060860e8a1f08cc566415388f2143c2208445012a054a287c47915ad143602982f50581142e0038005096e0fdc282c3cb0a070f1c27fc31b17fa11d42298c1489fb0fdc63740c98556032227bc47507421252277c2fb008113b6258891881cf10bc1dd805b05f2039a26cc4db04061a842b34499852e029611480a50455125e57784f716aa2b8a242c3c9078e10d41f684948127024c63a40a584e602940dd448389762c5218fc31f15221a72240ca09141511fe1fc847e875f0ebc1e5447f879600a41d74471887a0f22088cb6b0221119e111864b0371119613a82f0870f11d41c3445b85620bc21ccc2ad06ff0a541784335866a0dfc5384323873218dc191438388b60ea424a40d9875a0e0a06bc0d708ca205406c881288cb034c06a882881af207c40880d71039118e15582d105e10b1617a82c51589037e12183e501bd111e1d38186884310841d18494887f261c0c2892e88330bdc135417582ea04ea209c9b5079a272a208c27d01fd101623a8a70820f12ec5c88bfd08ea1252079c0eb01e6107c083440380523272200c03909410ffe23c847f0af10fee3448c3e87b30f1c63683ca87a70bfc52b43b78456089c6408baa8767015c13543af89360c6c23a8bfd078e31f42d2439d953a2c44347439784b608aa1c1c073180509862178260820f09dc083437185ea000c2d3436589420c440074363858a215a1b0c4a318650d7e2f685b886a30f8c1614117825e045c10c433f87c20b0a183c1f50f690b8e02a84dd067d0b8614b822a85bb0a5c51242af85f20aba166c4dd13e90b2e0bf8148858f2ca431642c385f20b0a162ca1903f90b0e07383bc858328dc2ed8218857f05fc18240e78006195a000c00101cd030e00080c2855f000415742b78002199a154c00115c9038600080e0854f00045fa42a380023002150c00114410a7e0008bc6853b0004420429b800219d2145c001076d0a160008b7e850300041b0426f800219ca135c0010b5509a6000867684cb00043384263800219f2130c00115f1091e0008a92848b000454a42318002167a10dc0010b3908660008a26842f000451e42058002170a101c001145d080600084d883ff000424c41fd800219ba001c0010005013e000804e822b000408a41db8002076a0fdc4b7094107e617e8a1e83eb00042d441a5894e06920f1c20f035905ae0b5822683c308ec256851e8153030416980a883a711dc2bc41c5897232320e1c40718dd06d62ac8b39083a0f1a0d0c179041205ea0ccc5830e2e03942c3418d8b362a0c23e85788313106420f83c6830f085405d417585b203bc09b4171856e16120b6c1390276050601080ee827f04fc60b89da827f10bc21989e482470b3c12f407180e22e82089c3b31931042e0e3819d02b1039e59183d881cb0f4c1e440c984e6187a061c2f90b5102e61e68b61146102061398381190a292203ac57d17ee15bc23b8453087d018e1e68afd14be28c4067851303f60a9c0e2869f0551010625984a0806f05fc5208148806300c42178431136100c64de8433134900060008031052e010401b8a7914922ea4031808100ea08cc0ff82288103) (ReplayFast.packedGroup 6 0xc8432d83ce81c701743b980470eae038c1a28b790fc21efc262814f004a2adc4e0414f898a0e4417a819b0db200d4192861b0d060e6a071c35900ba1dcc599880f008e1d5c03082f905ea0d343ff819b08921b641cf8a4b06161efc00e8035098a1fbc192840f0c6a18e432c8625079e11a42ba874110be038c026406180c2272202ec06113920be44db806109aa06f40db8bc1029e0d6440181b907d60fe44df84c300ba0d1c466812f0e6a139c39e405d89aa0fac1fc81bd037201840a789bf09860d64401835b00ba0fe40de81b900c2053c4df8047062206fc4648167025e273c20bc5750e790d6e03084d5029e0d6c1f58c4311310d6e03084d5029e06f40db82f9008e224c1ab835b19362b6c20a841707a6135c4d9447b825e1cf21b2c4e50ed9011e023831109a90d1e1ac82f9137a0fe4486431185f226dc1fc89068357030413680a48343125462c848482c30094573415195462a941a4404785f2011c4db414f89121234245847308f605841a3404789aa0fcc1f580d101fe0bcc154826d037606e410484c7008e06841a2815109360c44259836515ce053c2fb81aa82a308245d8811d0942007c0f7815105ce06a2263c03301fd0f0601c84a086cb0f041b244c3869a06845ed426d821e0a34148826c889f02d417843f58aea1bca1e9c3d310021eec262875287a70f4c3a284c10ea10f4e26384c30f710e9e13f8a9882532acc0948aaa86b30b740804353982606ea174cae70176134c1748ace864712cc54f40618a42018407f810107e60d64154c34906960dcc24341318966128c17984a0825712cc1e940ff85ee26aa051c3f70251018617a82f9132e138417b82f5179e03fc248838d06aa1454461834906960e8c1d283a707820efc5ba889102560aa403083f501461b1435c86cd0d821ad42278131081e19141a940a385ea028c08f87030e121be437f8131064501863d586bf00c21bf207fcbcf0a42121c07f8bcf0a42121c1a5452185f213541f589b689ab0bd44ce432b958611541a6418589662ff41958318830716a40c184d5030a259a288c22b0556089a286ca4b090f10e424344f38b5a292a1acc35906aa12521a3c49506d211cc1a344ed80ae0b0a26ac17f03050cae1958494899b15fc28d445b817a126215ec0c11849028617d80a1094107561ef858a837f272444c81bf127d04ae09582bd03aa13e2216c2cd128a27d2063c0c5018e2062215cc5908361252210c3ff137d00fe01f8b3c815f0bc45d48019015e04120f2c1e508330a3417841078056041a1afc35f044d0ede116824118bd0ece26f8204875f0bdc2904393807212740098b0a8687062463742bb80720aea0d6c039079212a425282290b2a06b218dc1810486253a183cb65052229e2168c3df0b4d0aee1fb83ae856b137c50642a985120292145c5eb0bea3122118c4290a1908760088c3e835b03041e38c5f0a3a09e429981b482f705ec113416982d20c4c01284b3003e17dc0d641af85a2116a0d0c3ad0b59066e0398ab8822b0aec2798c12821f09d413d8c5e81cf06dc06c809c819b06bc11340a18056068401c83b717b2089a046c37d0929020e02d88bc80cf016c17b8306807303044db808d1382129405088c900720be402b80671582033415182170cae172c073899f010610c444140e7894a273c1e6822f15421f8c1ee832f10b1033604689c1094e24fa046c0e7136e043c04680a111920be41d9408d811a028446482f900ae0c1a046c0a11192015c61084db010602f448380cd05f20284464812f023e023459381148107028446480391346015c52481df0105033605080cc821f25ac073c0e7136e02f448380a11192015c17c8b6d03be023207fc3591691028605084f112d5028662880e701fe028426e85da814302844e084a313910286087818101fe10bc0508177856a220a087cc2101fe137417b80390936002408784ad055224d2087c0ff085e09bc17b803909360024154899e81ff039c1a189aa81cf00e44ce40a1939e12a44e4408d825e126c0048007000607d410b8231009e195c2f585d30b820dac046831b09aa02841ee8bd701ba03d407b819b10a226c4022838102fa06f40a88147126d020e08780bd007223f40978083126a12b44cf83cd01ce2654001804f0cae0dac5928882819b24fc0e08899039e05da041c10f0182126c0048217009e174c1b580cd0106259418d830707ba270406e840901fd033602782310b8202341c9836b042e174c01c849b001203344b0831b09aa0f744b180dd033710bc14580c5022d033610b85d30b9607d42fa80030d16195c01c849b00120c1c34789c1094a03344cf831b08120f7442d80f701b903361e6822f11060334288842d0856151a0bbc007036e16cc650410f8182040617c89b681ff03dc42940db89ba033e02d841880cf2704253893f1582019c62840838072278a033c9c1094a019c11789ce80cf270425289cf01a20ed44e084a507ae128c24d8009019e0f340be817902ee087412481df0106019c0cd80ff102e03dc42c40cf845e2bf42f5808f8b9a19541e68883019e043c061408381a200e424d8009010604bc02b808f06d613b4118821b0b821744516808d014213340bc82410842036c07a80f70202213a266c4a50072126c006800902fa133457e8317133d13b625280390936)) (q (ReplayFast.packedGroup 6 0xfdc00f426b826217d200fc579187a0f6456e84ff0b4a2b54246801f067509860ca8be90361003e00783b2848f003c1824245801e0b0210dc00f0b55086600784d8822f003c08b4001801e00020edc00f03b5038600780e0842f003c4624215801e0a8a102c00f0541080e00784e28403003c12341ff801e2ffa0fec00f048907d6007821a83e7003c10c41f1801e085a0dfc00f040906d600782028363003c10041a9801e07fa0cac00f03f9000e0078002809f003c0274175801e17920b6c3df058505a62fa868e82c3003c15f414f801e168a09bcb130d1d04c600781f4810304c40408137026102064508080826f00e4040c297010208a2045c02501160c62098c131001a0b82087c181021d04c61e082e0825b03a45d180ee824f09640bd4113801e044a092c3e304862bec5218ad28227043c102824106bd043e00785f0821b003c0bf81fd0402285c516816315ea0b2a083c4ad04762afc556846b18721652080c5790b3e289207fc1d10701022e045831681f303041fc80290a062c62078cc7915b9039625284ee81ab0bc40ca825e813b0fe405f83c4811b11cc2db408b87d60dda042c17501d5011e135800f801e03fa01ec84910ce0604421400f801e040201ac4fb011a13e2007c00f09aa2b0c598800f069600d401e804709aa003c154808b07a216e40dc403d808e003c26a834b055206ec1e885b8806b00d404284d505f2003c023878d007a0dcc1bc80d50f021de4226857916d610d4243871900ba10ac205841d083e11b42c987750f121b7c04e878e81ab00d41fc83bf061a0c3c5a68785025a1c6422f810d0df50216007834909aa0214007808b09f204c45aa4085807a07c44e4808b0109011e0078349008e13541b9848707d630f205dc48508720f22054c2b11859027629280d5072a0fa2046c4a316a902160078085011a139c27587c6811b003c3e684e91009022e0d880e281130acc11f82ef03b9021e1ba808c810b003c3b883650eb901de1a58595037500d617b89ab03be0be417a899d136e011c21c8435087a00f41b9848707d601742c989d1037606dc5c28077187a018420e8127006a047c44c8aef158e135c0b0407785f209b44db40618836105461e4047801e0d2a01ec00f069100be2bc84bb020e30f200ec3871631003e07f801d008e04040308579187a10e40178087075a121c20e82f5003a011c0808579087230f41c1802f00e2018404383ad090e0f440608189165a284c1798085001e01dc10a810f007a07e45198a23109e061c0d488fd15c6298407b899b0dba1bcc27386ee807b08541d6806d007a02ea007c047020200740308579087200bc04382f5187a0e0c03880c1165a284c17983ab090e06241e88089013e003c054806d027205b4448812504b6047c4d085970069022617a899f13460064010884f099e23f457180f7133616041fa40878136027401080a902710216023801d020215e421c8c3d070600bc03881ab01e201de17a807680e3009418a402f820200742bc8439187a0e0c0608061008e0bd401788c3062616942598585037609b40db88c701e20f4a017c02f003a011c0808b6b0af210e461e838301820be417a80870faa1ca43d9846d0592021420686c9075a066c2438761031210740f986e50fb6035413883e70cc2189c14c82a500e21c12043c02f003a011c0808b6b0af210e461e838301822cb450982f50112022c1d6872f0e46121c20e83d10e72021c39a83390226039457189a3133e266c2c08416810f0e3c20682f705ea1304181814f064100be00e804702022dac2bc8439187a0e0c060806105f20bd43be87810e321dd4236840d071e232404386bd075a121c0c4841d0dbe1e2406a827107ce198432f85d70c7203e4190802f09820ce43c340898116022435c40e381820292030c4d5008e007408080e309260ea41d58313062a1694259802500c217dc2ac816081c7040400e804701c604dc415802509660c545298c3c826f040400e8047026e0c4c18a85a5096617dc00480610a0206d40b0c3d3138104de023801d0202292c21c83831879038e0808047026e0ea407184d4829f18dc324413785ea0074023899d01cb007c18a40e3865a1432030c20902d1017625b82611881011e1a2801d0af2040201ac70b0e261494387401d80c2135400e8035061a0de41a2837b06b20bcc17c831113a626dc46480d107d6125423083c101ca273c09b857508f500d600e82f909aa26dc1f584f2803b007402e8359071a0e841d483ab008e2ccc01a89d2808f011c17b82f50e861db43b0875908de053a01ac03509aa0e841d4838d05f2007402389b707ee27442c680e305ee0bd43aa87dd0f7a053e1b786470735038e17c84d506220e841d48b5312d626dc1fb89d1048600741ee85610abe03441d683a1091a17640b088c8806b0eb41d583a90742123426a801d00ba011c402876d0ea21ee43ec86d30ac200d43d881b10f0e022418888591192034400f8ae6818b0ea4199407787a6135c4cc401d803a0d6423e87de803b01743b9801d01e2201a00ec35900ba1dcc599880f00c20be417a80e31346265c2ba899f029e01dc389801d0fde0f240628039017e1bd42128518829f0d6402e87731666203c03082f501c6268c2bb857505f2265c0238757068a2de41df87e10f7e1fbc1c884c5081e) (ReplayFast.packedGroup 6 0x57c00e860f157e08ec0098aad059e007c12f82a305de0b340f78318803f2c6409d8528803b020c000833d003a0cb448389d1075e17d400f401d81820fe40148c3d18de31dc20d801d0629044e56a84fc803f074409b400185ba0cf40608001096e007c0608001183612dc19e8113058d0b6e06084b7003d044e1fb82da8003000419180ce80030cd4193808316d60ca449f805901820bec483852918960cc408982b5114e0604000411382260cce0c089c68663137c089818113810ca61988332864f0ca417d8509096612fc193432986520cd615184df14210ca61948333850a003c4ad432981060ca45b58331120e03041fc8029068603aa198c243050a003c1d785f507162832196c42d05450ca617d84b30546295c16643278546137433c84a0864b137c4ad432389be238a0c2c48f09160fac0c24083810612ec07c8907010612ec01788c8862f00ac25d80c102f609441248237980e0bc411b828d1559020e16e8317067a020a190c4230109013e0ef804e85770aec250431983a206da18bc069008d038617d8a6c81070164041402f805600bc2aa83dd04820382083c0c1020d0b6e25882da81ab09d406a420b85da082a0f2c1e903c900fe1d8803e814312ec05041cb8836072a181c5830af10ae6239840485670e4c5ca420385fe171a0fac2fb15ed01be15c806e828700e464b41278972049a020c1430081022e1f5808a80d3137c4c8406794ae247a031c93f0083012424c806700c6080c02080690a8a03044f48a491146016c1c081df026206f42f585f514be1a3c5028cb3140d01a6024849900c6080c029813103ea17ac2dd8545018227a414b838100d206f45018a5f00ea2812033c0630406012424c889f00ce0aca0f6c10d106d079e194831480c7018c02d830280c7151424c8039001a0ed410180410092157405e8913094229240ef816913e607544ee83e103ce018c4f841e79492079c0f68381052e32cc03a823906a6089429884cc85eb13744e4420384060a5c524838103be06f402d82f4861f016c161430d87c6198c346864f06d6174450b839c84071264024820306810ace05e8878840700e40068a6b056626ba031c22f079a2a8432686550b9228b4332820300c50ace47f829714920f8c0ef82b285ef1374438408b89660fcc045429f82620a2a0d3c3df07c2242a020c0410092069c02d830f057e236a0eac03913d9069e2da8057026217d462289ee808312640608499009201040ea81a711ae016c217816d0072209c47041d5834e234401c800d017a22ac526816914d623520b4c2af02d1069e0068039017a015c001863313560a7c0ea842f034e29ac491429f817a225c52481df053d010624c800d007201044ce426b84d62b4a163c3f7183613f41e38493070e2b52103c2890852076a0d3c36d16ad052e2b784570b1102ce0598ca0817308bc05c412b80b6015c2de40a385fa0c8c277812b0072028a08ac4b7023903f61968a7e81bf14ec32a863107be313a024c93f057a04540a582c7040e126422d854500920ee44d9828b01ee069c2ea80de80930c345bb82f70916123c180815f0092219c165849908b60a5c5a08be1097a0d146598622809321a417b80fd00910bde17b8349149610ec62142f786fa021c621843680e701cc17c414b85ba0b1c17b849900720b1c08a815f05fa29ac18b82970702292464f81bd03be07bc5ae8225045a052c10285e700ae285c34788d8862f116c48d4311869e29d2163c207022a0b1c18c831108b6069e1658381149212c40de81df00922aa442e4049852e0cd424c8007059612c40568099034e0df40248bef066213dc03d431185a20f7c14b8a4903be0acc2d785ed08b60a5c1c08a49066a06f40ef8a5f142a24241208be2858f081c1638311062e0c662a289c0862f0b2c25889d086230b4412185af188d0b1e18882c70582116c4814311858e0a6c168845b121612c416542c788b622a204cc2fd01322faa08ac3170622045415e8545114504561888317093200e417e8a6b022a0b74452411586220c5c24c803905fa29ac43f820704860f94524811503be0b1a18bc20706220bf4165845b052e29242a2849b10fa077c44a83e114d60acc44d431180a60a5c1c08a49037a077c17ac1310bea0bd2181c0c30bea0a5c1c08a49037a077c17aca1504820c0c112400180020edc1234207933a0bd41038311004a2b0c1bd845b196d0c46188899d09660b2a188c30f11910be62d981b6840f26740af820705f20472103c15f040d0c3e16089c0861b19741ae8ae315162bbc0eb856900690c1629a8224840f0a5c1c08a49040e07bc17282e716ba16c41a982250afa08fa181c22d04090be625b82970702292408a8207158607bc2fb82e516ba0d4c1128b71047d0bde2a289b285eb0de42c74115852e0e04524811517cd0bce1358162814711c45c3843d18360fcc05142e180a60afa138cb0104e217ba165ca1b043b00e424c412980360872051c12908ba15c4051856c8593090c07042c180ae0afe09887b482eb08b40ba42b384861a3c2f98a350a5d0ac60dc8acd037507160f28b6503890aa60f28466827b155c557813c824f009c05e8126854b0ef451a81b485470164023406b80d60a340d9408b892a0c9c04542a1942e190214cc52b045509c6516868684db0e5c12d852a803f))) (q (q (ReplayFast.packedGroup 6 0x9fc0e2402b89720b2a001c00f01d6000c01581a70536169a001c1e310ca000c02880828007000c16889d081d7003c14b82cb08b60e040dd81a7037a05bc2d382250bda19a2027c257004e02f40f2827d0259003e00788c8805702d425a80bd004e095c075824f055205e2007c99d009e04644db802b0976003c4d5404f809e00ac25d80b516da2ec41bc890715ae02f412b81210552120a027c4bb0056013a08cc119133904ce1f08bd682630f841b8405986da016208fc269135504761b68450810722644e484970952020a089c4db10ed02e621780b881b30bd44d5407785ee218a011cc5700ee03344a880bd03d6008c05a81bb036e2e140828221037a084403c82f102fa065c089814715de28b424081b080ef234c4ce80cd0b4201dc01880bd034e0c3c4d54077819a00e401180bd127e07ac05a81bb036e04145c28221043e06f410882f100f22e3c08e817d02260364577834b00ee10a428d81470bd628b432a81b107762194209411383d6008c0828447030e044c5464029805227aa08ec28304f201e2066c1eb0046047426484b514f206dc5c28291020a08441788249171e03340b9411d83d6095c0998a6302d609ec183411b815a004402240a7814e019208cc21d1855044e2468138804b00941bd834d057202da07ec2e701f9044620e8538820f0d5c28a405980b209a461d826481fb0bbc12580a081f3075c1ae8aef0b662dd2078c34b14962fec5d9838881d7093c25a825d16ca2c3a070c0b71495036e17282ed03de2e1206ac47519121102058c7df0a79028611c8226813f0f844fb409d896209b460283970a9a152c614408381062a2a045c43100a605b201acae315de0d740eb803481072b8c1ae8aef0cba075c2dc803480fb10c4122406d835219541f08a9706c501ae126806c80d3014c08f80e3006607cc14484290231017e26f887680ab2ea40dd402989be282a007c01f0bbd00060008025001e0fe461e805506f62b0c01481cb0629015600783f9016100a600783f9000200941bd834d01c22b0a00fc4df13a5003e000802505f6003c25b82ba801f2744000802501820bec02f8a67003e057c00784b3030a129c109850507e6022c248849915da0ba4041830b027a1342007c00f005226aa007c05f05ba015419e801f00d20f7402d806b121a07fc007406b848607f442c40698af2041c07840558002030417d8a6500bd007e02f8055003e02744b1401f803e26aa02ac05f062e000401282fb00be030424c8a67110a01a402a405f8052027c060849905f612cc52b842d00fa017c4d5893f03da016c135817f10b1017e01480b107e6027c000808b092201f402f896300fa00a40588001013e022c24882fb0966295c1f9805f01b625a202fc4b30002009410181eb01422fc402f809704a20354035818680fb0bec014809f0966295c00080c109321664204836b085a26ac02d807d139a2274142864305c502c600080250406030424c8579187a114c1ec8443062a0ffc57982b8813f00a4075406d846a089a014c001004a080c1bd8349149600a4071843908422b9c04f806d075a02c426940eb927e03ac0608499120e26ac02d828504d6003c19940eb82f625aa058c001004a0dec561834d065610e41b480b115cd02661bd8098813b00a4000802506f60474561834d0656027205fc0151251027621c849b15ce2ee41d68368810b0c944a64029800200941bd802880bb01a44bc40439312136c4c8402f813e111c04b402986920d3457183550872121c17483eb1635007e25d811d000301740008b6b018200bc04283f90052010c58c80eb187a041c21a801e810b0004017817b013a038c019828908b210a4042824510f50276017817b0002038c019828908b210a404281db0435017616e8001018200bc25b83f70a16306c61e8513086a01740894085839e0be43144043800211fc01480bf07f200bc259821307e20b1c2ce84031906121c042809d1812010c0ad40e1862a10e407e4067815608da017c067000200bc06082a311c1019e01788b50182000401782fb00ce0444071803303ce0a241488429115a03e446d84b301c22a7c46e821911bd044601782dd11c503e6121815f0a46097c18d4067805e05ec45f402f805e019c00080a312b2044447840a381c6081c019402f805e019c05181e711e1028e02b82c9025e0f7409881f10af217d42ee84290d1e2c9c08d402f80ce24bc03384bb0a9200bc478406780020bec16084b3014603e40718033153e0a2421484b305f6076c486806704322482160c17b0002038c01981e7051210a416681db05810b360ed88fa84bf29a411681bd044e06dc12f82ef03dd074e58b81d30b25079e00080c10052079c61f417b805612ec060817b0492038c0f28b6c800300044d541e7800e079a027c04f1761079e5a58439086a001c00281e685830b0448e41e787f202140c484871936005c1b981e6858f001c00283f90b3a100c52e837916320c8424342a3896e0fdc60d83c3078e10e41a4831315aa29fa027cb6d06d6013a0f1c215037d03c62bc80f1187904ee5a68c73079504de00985c481c30bec2598a5680030b7402d80010646011a041c0c1157e08ec2568aad059e097c17581990c7d000616e8000803f06241ed401d82b6078c0ae400180020cf400e80e105b5007606080010106) (ReplayFast.packedGroup 6 0x1744d54063800e006c042405980b6004c0bf805880bb116c02e896b00bf001c017805d006a24fc041804280bb00bc032800280870a7c009402f804e034403a80d8804f000c60381c10156113a00dc00700c50056173801b017a092c07d80ef173203a2009c02700260054064805c804f004c001806903a212ac57f805e802700540098027000601945dc839300e1009e00a80c9008600d4009c027002603244254027804e03ac01740278026032400a80428027019c00a802300ca01c40c883930566004c0ad802704e607ac03c4065980e074425581b70372064c07a81af031e055c11e806481eb12ac0e88b51175903ae00983fa80e3005407540678192005407181ab052201c4033804306320744255815702ce046a064c007005d030e0198487018202042a7824d0605022e0d580c100c20624026402f805e01a600a80d0805f00bc4db80f5000600d4028c069113100be01788c9019210c403880f5127e000c00a805705860afc1ee885901a2270401a832f00a22262038c00312d500fe60689e0805f000c00a80f5005e21dc0898845109621c401a882f004a218401f806910d100fe02980c301161ed443a836110d900be07a810b00d224fc001896b002a03d401781f905fa2fac01f810b136e01464ce801513a6014c218813102da0afc483805113a100fe195837b069a3254220807108f200fc5ed410b81ea00bc17e8beb113103d606484df1355032600a89d280ef06dc61381b8805f03044db80770072003425084b7127e12c400180bd002a032402e8a3901ea1ed415f865500b600bc4ef40f5856a27ba064c96b0192226417089c080ef02f4001885918a225ac4e88077120d032600a803501a101de12183e3017a05a415781df0bea1a440dd8b850bc2058c296821f05220884057817d0a860a1c07a80830401017e00a805f10c5005600a810f002a02ac6038076802b005403ac96b0093001c024401580ea0054085407781922eea00ac075002a01dc42c40c9851e0dfa03bc39305662ee4013401580ea047460384f103d629e40db81d1002a01dc5c780c91739047603a810b800e042c09b884a80eb018c08e810f021624ac14b8c5305ba0e04443807512ea06f44bd8a5f045e0f345f6411d821e042c05c892e821f0b7401140b98082314c446829705ba01d44c080b91319042e3708988819b08bc0bb8afd0ac617a2001c0230006030406640f9830205fc43740cf86962f0c1a44093991e0d2a01acaef006a0d7432e8ae308ae2dd407c80ad012502fe02080a3876a00c413789ac81030fb40d04055945a015202cc2f315ea091a02ac1810292043a028c09d138100be09989fc803b05841db82f2802b073402a4007802a03fc00a829703820074256823b04522d0c524800705ae028c2328bde803b00540e0829700a200bc00e859b177e11da00ec015003a0202017c2df1491007614b81c10702292402880590a1e0c1200ac15f002a12b411d802f1436070400e81d11872059c0d18ba6803b08ec256801d0246001c5ef815d0996244200ec23b021600740038abf0452047429881e1015219b200ec23b095a2f7c00e815c805f005411d80cf023e00bc0e8868902ce302c11481a3195500be00a823b019e069408f84ad017e319c091800703822f7c090817d05e20a445a1824105b20b5c179802f0255048e08f823b095a2afc1148291051a0bc431f85510152078208ec23b04522afc256846b0152161c2478536821708ec61c84ad0026042c091815d039a24441788127052209542ac40cf802a08ec61c842d019e26aa00ec01d0506244200ac15f002a074425581b703720a4408e811b02ae08240f7411b895608cc08d84f4823b07040e881b709562ea41198157034630e200ac01501a2011c041c0531131005600a81cf03822ee401c8143036e020c105811c825b216c4278c1910b9049e247841d0b0e2dba091c2331739048625382330346056a08fc1c7033e059a08ec23305e1046e1068462823322640718033051208c2053cc11014d04465c6811107b5040600081c281d7044c43840d190ca272205ac2910831028e0e38159041206ca041c0bf039e32942538155165e06dc1138275033a2f4a032c4f50a0e2d3c2488171175901561cc805480b30a542c88051829615ca027c053056d00f611381230451009600080248057008c01e40198032046a013c3670005008e0118003927e000c464400f891a0da2001c00316d600ac01380c1001e0b74028826707ba26ac4e984df009d014648a8a3900b1003e001802b004e0af4000800f0066038c492842905120a7429d84db123e316c10d404f886618f2015c0030056013c12c802702020f7408f404f800600ac027802705ba0854028404f804e000c00083e5009e0cf41b6858b070a18bc2e9808303a60f94068800116d604bc4d3882510420904293840718be208c0328517074d020e000838507ca034406082ff052604ec0c6812f134e209441082410a4e317c41188cf17120e9a027c9ab0057028c0014027800600044ce400f817a009c12b80b5014a089c02781b70c9605ca001c9b7119200ac001800f024e015c4d5842f067e241a015c00f000600ac018829b00ae05b4028c643135e04744ec402b852e1a140d3811e800726dc464800f000600ac12c84b9016a100414c82270456)) (q (ReplayFast.packedGroup 6 0xe0288003004e0034017803f1135000e0138017060201ec034828d05220a24003893f05fa29cc0358077037a013c5d48b65001e009c003848f091224fc1808049027202bc651810300ba0dac001831f136e271c03289028007009c00d8aeb0482035c00188388037001c0c0802b008201f44164017804e001c49f8301023201ec01c800f0912123c2488017036e06ec59a81bd01120774563829105de083c00d8c0500da04e4057824100ba2bac1b5817f00aa01645168a1914be0c2441d83e110d5006e0db81bd004e001c49f855700aa016400d8a2d143226ec54d8a5f0062008404d836b148a0c7426b89c2806302bc43940178072009c02482fd03be2ea400980bf002e00c2029c06d04fe014a007c0270092024c04183a1001e2fea029c0270092122465180b0802f009c0038a23004201bc07d80168063009c00a8053112600c443e4039804e1f141468b85017a00e205fc24100cd01ee013804900f502f61208044814712c4126854d014502ee03188c88087010c01340b98ad60b544d48578816f123424980b4807b2e6c0db4009801200f2014c0090051007e004801e8103002404040b580120402059c009028102b600480f281430024050406b801201aa055c0090279029600481288147002414c409f801202ea04cc0090341025e0048a86812b00240cc409180120622005c0090015023e0048a6e80df0024074406d8012089a02fc0e30522017c62f4027804e25aa034c0090149017607383488083010407c40398012088a011c37b001e0d32009c09502a6292a004c0bd120e0024628400d95d2004a004c009004625aa004c0390862001c49f800d00ba002403483e309da2322034c06d000603944e2400980ba00e42ae8007127e003405e800900de03940478091135601a400189c481230264012408f807210c4003893f001a2264029800306a22712037c039001a01bc4d5806d005e2672036c06d134101be004806913a100e6003893f001a010404889d8801b001c0068039127e010402e8a7303f6274c032c06500da016451682a11331017602e808f00de02444ea406f80ba001c04789410082275c00d806d00c60a144cf88df022a01ba047c05d000e24fc023822f011d017601180c103ee01741f183e112de07544b04091855e011a042c06311bd008e06080090046301c05581c105e20a4412881e916be08940a681b280db0f84218806c81070da4049407b81e20354007c349016e115400740799432016203ac0bd01f901c617881c900ed000e001826080df000c051406d80060a92034c00306190196001856480c7000c10b405d8006098a025c003036900ee00881b703722cbc105828d0d2607ba018c00300d900be00180de8037000c0df401980a6004a005cbeb093a2ee4005401580060ada005c00b0076005400c802f003602b40328105001a02446138228803700c45ae82fb05fe006c17e813f088a04d4399804b025e230a025c2fb121d00c61208031008b077c033403183762e140db82cf18d100be00c800d045614440088291005d006600a803b05fe002c17d82fd00220b9c00c8063046a09f413f827b04e6006c09a804b088a0c74018813f0e661bb43d280d311f900c6006801b0456127c2958003127e0bf402e82c5017e232c04f890a80330bbc01d82fd05fe002c00682fb0022089c114824104ee09d413c8019008a24fc00d8445006206dc0ef805d00d2019c60f40698f321d3c0a2876880cf000c0b2405d85fe0bf450780128063006c24e81d700de244417f83d705fa111401886ed018e1f9a00ac00d00ba00541258063044d0176006805d045608a412982b080bb0044148828d005f00bc178405b8392328201dc2fd05fe01744b1800300760bfc02e88bf00b60bec21782a712c100ee01d806705da072405680111941019e0068067044e0066034827704ea0062034c2cf00221a5c17882ad0b9d019e056800b0556018c23182d305e1018e13e827b003100ee01d805b85fe01744b2403b80060034114822d04560bfc02e801100ce016c217803b11f201a403188bf022e0764188820480c709cc056806300cb002c032406985fe0174493403b80ce0bfc02e82fb12e6000c006822b04a60e5c114827305fe01744b78b8b06d60db445f8a2b159a0f7c355803a80cf0bf417f805d12c5019616b82d9012d018e048844a80bf0934178405d893a127c2e1802280b3000c0ca4055800606c2027c00302ea3012023c0030351010e001814e807f000c027402f839202ca014c2f10c7e028200fc003000e24fc08681b100aa20d200ec08b188601ea009c047000700740018012803b00bc00e8013802625aa00ec0ab003a301c05a401d980e308c4058b928027001c49f804100be00fc00984df003e007402080290502279a01fc04100b228e2009c04100b228e4031801f002603dc14580430baa1954020803f07c2032c06e401f8082007c02e4063803a0104014405d803a0104014801302fe010402c805d00ca018c0928a3880cb0f34066406393f600bc0fa89f880bb004c0bf804100b200bc48b812501ee280408481f513fd0076009817f00ba007402d89aa80bb010402f405980ba26ac00f805900ca018c02e802f000602e2032c0ff005d018e001892e80b3017402c804100c50166032800709be256c05e805880cb) (q (ReplayFast.packedGroup 5 0x26ac000802702be00d400c88988003000c00080bb004d00060008027009200940058022800726740018027000e24fc180804902be004c00f80db002a01a41488005001a003c06784890916200c1ea8043001200ec0e480a104720bc413c851c8013217401780631065001600a83010006007c00b802702be036c0098049012a0014019843900220072002c033087210d4013815f01b6029c5b5806905220c0400b8007127e001400d81b7007a01fc0ef82ef06ae310c00483d1045a30f401b8271011a15ec436401b804e057c0de81c9014200a412084a5004100160198439014e01a41488075000a0bc462181c900fd00561808003003e005c013815f01b6004c17e802b035600cc0718b6b002a10e4148803100360014621848701560d241d183a509ad001604883ef01da02b4125800500b60bc200dc017006200cc21c802702be036c17e80b7005a02d4067809700c200f400d82ef001100c60198439014a022c05a402b804e001c49f830102be015402c8a2d142e3124015803b037a297c042402b809628d4018401f8026000c0138007127e0c04005801f005601540258059145a28d450b8c49006304b4429402b8006009c024806905220a3401882ef046a028413c802b094a00a4054851e8057000c034803105220bbc05082410016009c003893f02be019c0ef81b7037a008621f8aea803f041c17e802702be06ac01980e3090e00c403082ef02a2007c25e801514360f4411a81ac803f154c26b4015800e057c2578c5c8027000c0348015002600cc21c801f020e030c018401f802600cc21c843500d20a340538027009202e41488007127e0c040af8017003e020404f80c30132150408882f10116090425881c9036e077c50a85ef145a060c57e89ce803f01a4146849306ae31c41a4807f07ba0dac0de81c90612017c58e862a802f009c0af82f903362f141a440138602009c024815f001a004c0678073002d004e0348027000e24fc024800b00620934036802b045a09fc13e8021003e02cc0c5836b07ba004c18481b7161a18aa018c28d052201c2015c3d700d20a34013800706020124036823f0822028c13f8053066e007c1b58087084e0f7403c8308803f009c0248a4b192a159a00bc02700920034034828d000e0c04067800f0916005c00f806d047e006c05180c4803f01a41468291004e090412682f1039201140db401b85fa009c003815f047e09ec177827d007a01340168096802f122c602825b013a0ff42ad808f0ef614f200ac069051a0a44001802705fa057c539806b05e2072403b803b004e005402b801e801f009c024838901c1003624883570125) (ReplayFast.packedGroup 0 0x470a7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18608 : (runProg 6 (evenMask 217) (s18608,get4 s18608 0) p18608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h34 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h117 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6553 u34 34) u55 55) u98 98) u119 119)
  have u80 := (R (R (R (R Z6554 u34 34) u55 55) u98 98) u119 119)
  have u64 := (R (R (R (R Z6555 u34 34) u55 55) u98 98) u119 119)
  have u128 := (R (R (R (R Z6556 u34 34) u55 55) u98 98) u119 119)
  have u10 := (R (R (R (R (R Z7253 u34 34) u55 55) u74 74) u98 98) u119 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18608 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4711,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1218 32),Z7817,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2237,Z3531⟩,⟨⟨(R Z298 u69 69),Z6946,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1456 96),(R u112 Z2435 112),Z3830⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z7355 u34 34) u98 98),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1765,(R (R Z2887 u119 119) u128 128),Z4153⟩,⟨⟨Z993,(R (R Z7614 u55 55) u119 119),Z993,Z993⟩,(R Z2024 u119 119),(R Z3205 u128 128),Z4399⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5286,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u89 Z1292 89),(R u112 Z2285 112),Z3616⟩,⟨⟨Z353,Z7011,Z353,Z353⟩,(R u32 Z1531 32),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z3870⟩,⟨⟨(R u13 (R u10 Z678 10) 13),(R (R Z7392 u55 55) u119 119),(R u13 (R u10 Z678 10) 13),(R u13 (R u10 Z678 10) 13)⟩,(R Z1839 u34 34),(R Z2997 u121 121),Z4213⟩,⟨⟨Z1029,(R (R Z7739 u34 34) u98 98),Z1029,Z1029⟩,(R u112 Z2058 112),Z3320,Z4489⟩⟩,⟨⟨⟨Z184,Z6797,Z184,Z184⟩,Z1360,(R Z2344 u77 77),Z3666⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z7106,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R u32 Z1575 32),Z2645,Z4011⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7528 u34 34) u98 98),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1896,(R Z3051 u121 121),Z4251⟩,⟨⟨(R Z1116 u21 21),(R (R (R (R Z7755 u34 34) u55 55) u98 98) u119 119),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2122,Z3384,Z4597⟩⟩,⟨⟨⟨Z262,(R (R Z6852 u55 55) u119 119),Z262,Z262⟩,Z1413,(R u112 Z2388 112),Z3724⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7168 u55 55) u119 119),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1608 96),Z2734,Z4081⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7588 u34 34) u98 98),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R Z1971 u98 98),Z3109,Z4339⟩,⟨⟨(R Z1169 u21 21),Z7775,(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2204,Z3460,Z4647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1232 96),(R (R Z7823 u55 55) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2241,Z3539⟩,⟨⟨Z310,Z6964,Z310,Z310⟩,Z1466,(R u112 Z2472 112),Z3848⟩,⟨⟨(R u13 Z620 13),(R (R Z7359 u34 34) u98 98),(R u13 Z620 13),(R u13 Z620 13)⟩,(R (R Z1791 u3 3) u51 51),Z2946,Z4163⟩,⟨⟨Z1011,(R (R Z7623 u55 55) u119 119),Z1011,Z1011⟩,(R Z2028 u119 119),(R Z3210 u128 128),Z4411⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5357,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u89 (R Z1305 u81 81) 89) u121 121),Z2295,Z3620⟩,⟨⟨(R Z378 u16 16),(R (R Z7058 u34 34) u98 98),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1535 32),(R u113 Z2553 113),Z3877⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z7492,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1851,Z3009,Z4223⟩,⟨⟨Z1036,(R (R Z7743 u34 34) u98 98),Z1036,Z1036⟩,(R u112 Z2067 112),Z3325,Z4505⟩⟩,⟨⟨⟨Z190,Z6811,Z190,Z190⟩,(R u89 Z1388 89),(R u48 Z2351 48),Z3683⟩,⟨⟨(R u10 Z478 10),(R (R (R (R Z7133 u34 34) u55 55) u98 98) u119 119),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u32 Z1580 32),(R (R Z2651 u50 50) u51 51),Z4019⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z7535 u55 55) u119 119),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R (R Z1920 u69 69) u117 117),(R Z3078 u64 64),Z4281⟩,⟨⟨(R u85 Z1124 85),(R (R (R (R Z7759 u34 34) u55 55) u98 98) u119 119),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2134 u121 121),Z3412,Z4609⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6865 u55 55) u119 119),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1420 32),(R u48 Z2405 48),Z3763⟩,⟨⟨Z559,Z7311,Z559,Z559⟩,(R u96 Z1645 96),Z2750,Z4097⟩,⟨⟨Z968,(R (R Z7592 u34 34) u98 98),Z968,Z968⟩,(R Z1976 u98 98),Z3141,Z4352⟩,⟨⟨(R u85 Z1185 85),Z7797,(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2212,Z3493,Z4661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4921,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1241 96),(R (R Z7851 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2261 48),Z3572⟩,⟨⟨Z334,(R (R Z6992 u34 34) u98 98),Z334,Z334⟩,(R u89 (R u85 Z1503 85) 89),(R u112 Z2478 112),Z3856⟩,⟨⟨(R u13 Z633 13),Z7370,(R u13 Z633 13),(R u13 Z633 13)⟩,Z1811,(R (R Z2970 u50 50) u57 57),Z4181⟩,⟨⟨Z1018,(R (R Z7629 u55 55) u119 119),Z1018,Z1018⟩,(R u48 Z2038 48),Z3250,Z4433⟩⟩,⟨⟨⟨Z158,Z6734,Z158,Z158⟩,(R Z1329 u25 25),(R u13 Z2314 13),Z3649⟩,⟨⟨Z386,Z7088,Z386,Z386⟩,(R u96 Z1549 96),(R u113 Z2603 113),Z3973⟩,⟨⟨(R u13 Z739 13),Z7498,(R u13 Z739 13),(R u13 Z739 13)⟩,Z1864,Z3034,Z4233⟩,⟨⟨(R u85 Z1070 85),(R (R Z7747 u34 34) u98 98),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2074 112),Z3331,Z4539⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6840 u34 34) u98 98),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u89 Z1397 89),(R u48 Z2364 48),Z3701⟩,⟨⟨Z512,Z7145,Z512,Z512⟩,(R u96 Z1600 96),Z2675,Z4029⟩,⟨⟨Z922,(R (R Z7548 u55 55) u119 119),Z922,Z922⟩,Z1934,Z3093,Z4299⟩,⟨⟨(R u85 Z1128 85),(R (R (R (R Z7764 u34 34) u55 55) u98 98) u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2165,Z3424,Z4621⟩⟩,⟨⟨⟨Z288,(R (R Z6874 u55 55) u119 119),Z288,Z288⟩,(R u32 Z1432 32),(R u48 Z2411 48),Z3769⟩,⟨⟨Z563,(R (R Z7316 u55 55) u119 119),Z563,Z563⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2779,Z4113⟩,⟨⟨Z982,(R (R Z7596 u34 34) u98 98),Z982,Z982⟩,(R Z2002 u55 55),(R (R Z3156 u117 117) u121 121),Z4363⟩,⟨⟨Z1201,Z7805,Z1201,Z1201⟩,Z2224,Z3500,Z4673⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5122,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1247 96),(R u112 Z2275 112),Z3591⟩,⟨⟨(R Z348 u69 69),(R (R (R (R Z6997 u34 34) u55 55) u98 98) u119 119),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1519,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3861⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z7377,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,Z1815,(R Z2993 u121 121),Z4199⟩,⟨⟨Z1024,(R (R Z7735 u34 34) u98 98),Z1024,Z1024⟩,(R u48 Z2045 48),(R (R Z3261 u119 119) u128 128),Z4452⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z6773,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u89 Z1340 89),Z2332,Z3656⟩,⟨⟨(R Z404 u80 80),Z7094,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1559 96),(R u113 Z2616 113),Z3983⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7524 u34 34) u98 98),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z1868 u98 98),(R Z3046 u121 121),Z4243⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7751 u34 34) u98 98),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2107 u9 9) u57 57),Z3359,Z4575⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R (R Z6844 u34 34) u55 55) u98 98) u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u89 Z1401 89),(R u112 Z2378 112),Z3708⟩,⟨⟨Z531,Z7156,Z531,Z531⟩,(R u96 Z1604 96),Z2680,Z4047⟩,⟨⟨(R Z932 u81 81),(R (R Z7562 u55 55) u119 119),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1958,(R Z3103 u128 128),Z4331⟩,⟨⟨Z1133,(R (R Z7768 u34 34) u98 98),Z1133,Z1133⟩,(R (R Z2187 u74 74) u98 98),Z3443,Z4635⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6893,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1446 96),(R u112 Z2431 112),Z3799⟩,⟨⟨(R Z590 u16 16),(R (R Z7322 u34 34) u98 98),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u49 (R u1 Z1679 1) 49),(R Z2784 u117 117),Z4123⟩,⟨⟨(R Z986 u81 81),(R (R Z7608 u55 55) u119 119),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2014,(R Z3182 u64 64),Z4387⟩,⟨⟨(R u32 Z1210 32),(R (R Z7812 u55 55) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2230,Z3508,Z4697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4713,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1219 32),Z7818,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2238,Z3533⟩,⟨⟨Z300,(R (R Z6949 u34 34) u98 98),Z300,Z300⟩,(R u96 Z1457 96),(R u112 Z2436 112),Z3831⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z7356 u34 34) u98 98),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1770,(R (R Z2888 u119 119) u128 128),Z4155⟩,⟨⟨Z999,Z7615,Z999,Z999⟩,Z2025,(R Z3206 u128 128),Z4401⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5289,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u89 (R Z1301 u81 81) 89),(R u112 Z2286 112),Z3617⟩,⟨⟨Z354,Z7016,Z354,Z354⟩,(R u32 Z1532 32),(R u113 Z2549 113),Z3871⟩,⟨⟨(R (R (R Z718 u74 74) u77 77) u80 80),(R (R Z7393 u55 55) u119 119),(R (R (R Z718 u74 74) u77 77) u80 80),(R (R (R Z718 u74 74) u77 77) u80 80)⟩,(R Z1840 u34 34),Z2999,Z4215⟩,⟨⟨Z1030,(R (R Z7740 u34 34) u98 98),Z1030,Z1030⟩,(R u112 Z2061 112),Z3321,Z4493⟩⟩,⟨⟨⟨Z187,Z6799,Z187,Z187⟩,Z1380,(R Z2345 u77 77),Z3670⟩,⟨⟨(R u10 Z471 10),(R (R Z7128 u34 34) u98 98),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u32 Z1577 32),Z2646,Z4013⟩,⟨⟨Z883,(R (R Z7530 u34 34) u98 98),Z883,Z883⟩,Z1897,Z3052,Z4255⟩,⟨⟨(R Z1117 u21 21),(R (R Z7756 u34 34) u98 98),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R Z2130 u121 121),Z3385,Z4601⟩⟩,⟨⟨⟨Z263,(R (R Z6859 u55 55) u119 119),Z263,Z263⟩,(R u32 Z1414 32),(R u112 Z2389 112),Z3756⟩,⟨⟨Z545,(R (R Z7169 u55 55) u119 119),Z545,Z545⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2743,Z4089⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7589 u34 34) u98 98),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R Z1973 u98 98),Z3113,Z4341⟩,⟨⟨(R (R Z1170 u21 21) u55 55),(R (R Z7778 u55 55) u119 119),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,Z2205,Z3465,Z4649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1235 96),(R (R Z7829 u55 55) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2242,Z3540⟩,⟨⟨Z320,Z6966,Z320,Z320⟩,(R (R Z1488 u21 21) u25 25),(R u112 Z2473 112),Z3849⟩,⟨⟨(R u13 Z621 13),(R (R Z7360 u34 34) u98 98),(R u13 Z621 13),(R u13 Z621 13)⟩,Z1796,Z2958,Z4167⟩,⟨⟨Z1012,Z7626,Z1012,Z1012⟩,(R Z2029 u119 119),Z3211,Z4413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5732,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R u13 Z2302 13),Z3642⟩,⟨⟨(R Z379 u16 16),Z7060,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u96 Z1546 96),(R u113 Z2555 113),Z3881⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z7493,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1852,Z3018,Z4225⟩,⟨⟨Z1037,(R (R (R (R Z7744 u34 34) u55 55) u98 98) u119 119),Z1037,Z1037⟩,(R u112 Z2070 112),Z3326,Z4519⟩⟩,⟨⟨⟨Z191,(R (R Z6814 u55 55) u119 119),Z191,Z191⟩,(R u89 Z1389 89),(R u48 Z2359 48),Z3686⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R (R Z7135 u34 34) u98 98),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,(R u32 Z1581 32),Z2663,Z4021⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z7537,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R (R Z1922 u69 69) u117 117),Z3080,Z4289⟩,⟨⟨(R u85 Z1125 85),(R (R Z7760 u34 34) u98 98),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2135 u121 121),Z3417,Z4613⟩⟩,⟨⟨⟨Z285,Z6866,Z285,Z285⟩,(R u32 Z1424 32),(R u48 Z2406 48),Z3764⟩,⟨⟨Z560,Z7312,Z560,Z560⟩,(R u96 Z1648 96),Z2754,Z4101⟩,⟨⟨Z971,(R (R (R (R Z7593 u34 34) u55 55) u98 98) u119 119),Z971,Z971⟩,Z1977,Z3147,Z4353⟩,⟨⟨(R u85 Z1186 85),(R (R Z7799 u55 55) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2217,Z3495,Z4665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1242 96),(R u112 Z2269 112),Z3574⟩,⟨⟨Z336,(R (R Z6994 u34 34) u98 98),Z336,Z336⟩,(R u89 Z1505 89),(R u112 Z2481 112),Z3857⟩,⟨⟨(R u13 Z634 13),Z7371,(R u13 Z634 13),(R u13 Z634 13)⟩,Z1812,(R (R Z2971 u50 50) u57 57),Z4187⟩,⟨⟨Z1019,Z7631,Z1019,Z1019⟩,(R u48 Z2039 48),(R (R Z3258 u119 119) u128 128),Z4441⟩⟩,⟨⟨⟨Z159,Z6741,Z159,Z159⟩,(R u89 Z1335 89),(R u13 Z2315 13),Z3651⟩,⟨⟨Z391,Z7090,Z391,Z391⟩,(R u96 Z1556 96),(R u113 Z2604 113),Z3977⟩,⟨⟨(R Z749 u16 16),Z7500,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1865 u98 98),Z3035,Z4236⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7748 u34 34) u98 98),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u112 Z2076 112),Z3333,Z4559⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),(R (R Z6841 u34 34) u98 98),(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,(R u89 Z1398 89),(R u112 Z2375 112),Z3703⟩,⟨⟨Z518,Z7146,Z518,Z518⟩,(R u96 Z1601 96),Z2677,Z4035⟩,⟨⟨Z926,Z7550,Z926,Z926⟩,(R Z1945 u34 34),Z3098,Z4303⟩,⟨⟨(R u85 Z1129 85),(R (R (R (R Z7765 u34 34) u55 55) u98 98) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2168,Z3427,Z4625⟩⟩,⟨⟨⟨Z289,(R (R Z6878 u55 55) u119 119),Z289,Z289⟩,(R u96 Z1440 96),(R u112 Z2428 112),Z3771⟩,⟨⟨Z564,Z7317,Z564,Z564⟩,Z1659,Z2780,Z4115⟩,⟨⟨(R Z983 u81 81),(R (R Z7601 u55 55) u119 119),(R Z983 u81 81),(R Z983 u81 81)⟩,Z2004,(R (R Z3157 u117 117) u121 121),Z4367⟩,⟨⟨(R u32 Z1203 32),Z7806,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2226,Z3503,Z4681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5172,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u89 Z1281 89),(R u112 Z2279 112),Z3613⟩,⟨⟨(R Z349 u69 69),(R (R Z6999 u34 34) u98 98),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1521 32),(R u113 Z2506 113),Z3865⟩,⟨⟨(R u13 (R Z644 u9 9) 13),(R (R Z7379 u55 55) u119 119),(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,Z1817,(R Z2994 u121 121),Z4203⟩,⟨⟨Z1025,(R (R Z7736 u34 34) u98 98),Z1025,Z1025⟩,(R u48 Z2047 48),(R (R Z3262 u119 119) u128 128),Z4457⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6776,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u89 Z1342 89),Z2335,Z3658⟩,⟨⟨(R Z405 u80 80),(R (R Z7097 u34 34) u98 98),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1560 96),(R u113 Z2617 113),Z3993⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7525 u34 34) u98 98),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R Z1870 u98 98),(R Z3047 u121 121),Z4245⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7752 u34 34) u98 98),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2108 u9 9) u57 57),Z3372,Z4579⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),(R (R Z6845 u34 34) u98 98),(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,(R u89 Z1402 89),(R u112 Z2385 112),Z3712⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7159 u55 55) u119 119),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u96 Z1605 96),(R u49 Z2686 49),Z4053⟩,⟨⟨(R Z933 u81 81),(R (R Z7563 u55 55) u119 119),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1959,(R Z3104 u128 128),Z4333⟩,⟨⟨Z1138,Z7769,Z1138,Z1138⟩,(R (R Z2188 u74 74) u98 98),Z3445,Z4639⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6897 u55 55) u119 119),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1450 96),(R u112 Z2432 112),Z3810⟩,⟨⟨Z599,(R (R Z7328 u55 55) u119 119),Z599,Z599⟩,(R u113 (R u65 Z1701 65) 113),(R Z2785 u117 117),Z4135⟩,⟨⟨(R Z988 u81 81),Z7609,(R Z988 u81 81),(R Z988 u81 81)⟩,Z2016,(R Z3184 u64 64),Z4389⟩,⟨⟨(R u32 Z1212 32),(R (R Z7813 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2231,Z3510,Z4701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1221 32),Z7820,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2239,Z3536⟩,⟨⟨Z308,(R (R Z6961 u34 34) u98 98),Z308,Z308⟩,(R u96 Z1458 96),(R u112 Z2437 112),Z3842⟩,⟨⟨(R Z616 u80 80),(R (R Z7357 u34 34) u98 98),(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1788 u3 3) u51 51),(R (R Z2890 u119 119) u128 128),Z4159⟩,⟨⟨Z1005,Z7617,Z1005,Z1005⟩,(R Z2026 u119 119),(R Z3207 u128 128),Z4403⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5291,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R u112 Z2287 112),Z3618⟩,⟨⟨Z356,Z7020,Z356,Z356⟩,(R u32 Z1533 32),(R u113 Z2550 113),Z3874⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u80 80),(R (R Z7394 u55 55) u119 119),(R (R (R Z719 u74 74) u77 77) u80 80),(R (R (R Z719 u74 74) u77 77) u80 80)⟩,(R Z1841 u34 34),Z3005,Z4217⟩,⟨⟨Z1031,(R (R Z7741 u34 34) u98 98),Z1031,Z1031⟩,(R u112 Z2064 112),Z3322,Z4496⟩⟩,⟨⟨⟨Z188,(R (R Z6802 u55 55) u119 119),Z188,Z188⟩,(R Z1381 u25 25),(R Z2346 u77 77),Z3675⟩,⟨⟨(R u10 Z472 10),(R (R Z7129 u34 34) u98 98),(R u10 Z472 10),(R u10 Z472 10)⟩,(R u32 Z1578 32),Z2647,Z4015⟩,⟨⟨Z894,Z7531,Z894,Z894⟩,Z1899,Z3054,Z4275⟩,⟨⟨(R Z1119 u21 21),(R (R Z7757 u34 34) u98 98),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2131,Z3397,Z4605⟩⟩,⟨⟨⟨Z267,Z6860,Z267,Z267⟩,(R u32 Z1418 32),(R u112 Z2390 112),Z3760⟩,⟨⟨Z548,Z7307,Z548,Z548⟩,(R u96 Z1643 96),Z2748,Z4091⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z7590 u34 34) u98 98),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1974,Z3121,Z4345⟩,⟨⟨(R u85 Z1175 85),Z7781,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2209,Z3488,Z4653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1236 96),(R (R Z7839 u55 55) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2247 48),Z3542⟩,⟨⟨(R Z321 u3 3),(R (R Z6967 u55 55) u119 119),(R Z321 u3 3),(R Z321 u3 3)⟩,(R u89 (R u85 Z1497 85) 89),(R u112 Z2474 112),Z3854⟩,⟨⟨(R u13 Z622 13),(R (R Z7361 u34 34) u98 98),(R u13 Z622 13),(R u13 Z622 13)⟩,Z1808,Z2959,Z4169⟩,⟨⟨Z1016,(R (R Z7627 u55 55) u119 119),Z1016,Z1016⟩,Z2030,Z3223,Z4415⟩⟩,⟨⟨⟨Z139,Z6725,Z139,Z139⟩,Z1307,(R u13 Z2308 13),Z3644⟩,⟨⟨Z380,(R (R Z7064 u55 55) u119 119),Z380,Z380⟩,(R u96 Z1547 96),(R u113 Z2557 113),Z3884⟩,⟨⟨Z724,Z7494,Z724,Z724⟩,Z1853,(R (R Z3023 u51 51) u57 57),Z4229⟩,⟨⟨Z1040,(R (R Z7745 u34 34) u98 98),Z1040,Z1040⟩,(R u112 Z2071 112),Z3327,Z4525⟩⟩,⟨⟨⟨Z192,Z6815,Z192,Z192⟩,(R u89 Z1390 89),(R u48 Z2362 48),Z3697⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z7136 u34 34) u98 98),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R u32 Z1582 32),Z2664,Z4023⟩,⟨⟨Z920,(R (R Z7542 u55 55) u119 119),Z920,Z920⟩,(R (R Z1923 u69 69) u117 117),Z3087,Z4293⟩,⟨⟨(R u85 Z1126 85),(R (R Z7762 u34 34) u98 98),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u10 Z2146 10),Z3418,Z4615⟩⟩,⟨⟨⟨Z286,(R (R Z6870 u55 55) u119 119),Z286,Z286⟩,(R u32 Z1430 32),(R u48 Z2408 48),Z3765⟩,⟨⟨Z561,Z7313,Z561,Z561⟩,(R u96 Z1649 96),(R Z2756 u50 50),Z4104⟩,⟨⟨Z979,(R (R Z7594 u34 34) u98 98),Z979,Z979⟩,Z1990,(R (R Z3152 u117 117) u121 121),Z4355⟩,⟨⟨(R u85 Z1188 85),Z7803,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2218,Z3496,Z4669⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4946,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1244 96),(R u112 Z2273 112),Z3575⟩,⟨⟨Z346,(R (R Z6995 u34 34) u98 98),Z346,Z346⟩,(R u85 Z1507 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3859⟩,⟨⟨(R u13 (R Z639 u9 9) 13),(R (R Z7373 u55 55) u119 119),(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,Z1813,Z2985,Z4193⟩,⟨⟨Z1022,(R (R Z7733 u34 34) u98 98),Z1022,Z1022⟩,(R u48 Z2041 48),(R (R Z3259 u119 119) u128 128),Z4445⟩⟩,⟨⟨⟨Z160,Z6742,Z160,Z160⟩,(R u89 Z1337 89),Z2326,Z3653⟩,⟨⟨(R Z400 u80 80),(R (R Z7091 u55 55) u119 119),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1557 96),(R u113 Z2605 113),Z3979⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z7522 u34 34) u98 98),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1866 u98 98),Z3043,Z4239⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7749 u34 34) u98 98),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z2083,Z3339,Z4565⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6842 u34 34) u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u89 Z1399 89),(R u112 Z2376 112),Z3704⟩,⟨⟨Z519,Z7150,Z519,Z519⟩,(R u96 Z1602 96),Z2678,Z4041⟩,⟨⟨(R Z930 u81 81),Z7551,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1953,(R Z3100 u128 128),Z4307⟩,⟨⟨(R u85 Z1130 85),(R (R Z7766 u34 34) u98 98),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R (R Z2184 u74 74) u98 98),Z3428,Z4627⟩⟩,⟨⟨⟨Z292,(R (R Z6879 u55 55) u119 119),Z292,Z292⟩,(R u96 Z1444 96),(R u112 Z2429 112),Z3773⟩,⟨⟨Z565,Z7318,Z565,Z565⟩,(R u49 (R u1 Z1675 1) 49),(R Z2782 u117 117),Z4119⟩,⟨⟨(R Z984 u81 81),Z7605,(R Z984 u81 81),(R Z984 u81 81)⟩,Z2007,Z3163,Z4383⟩,⟨⟨(R u32 Z1206 32),(R (R Z7808 u55 55) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2228,Z3505,Z4689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5196,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u89 Z1283 89),(R u112 Z2280 112),Z3614⟩,⟨⟨(R Z350 u69 69),(R (R Z7000 u34 34) u98 98),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1523 32),(R u113 Z2509 113),Z3866⟩,⟨⟨Z671,(R (R Z7384 u55 55) u119 119),Z671,Z671⟩,Z1818,(R Z2995 u121 121),Z4205⟩,⟨⟨Z1027,(R (R (R (R Z7737 u34 34) u55 55) u98 98) u119 119),Z1027,Z1027⟩,(R u48 Z2048 48),Z3317,Z4461⟩⟩,⟨⟨⟨Z179,Z6793,Z179,Z179⟩,Z1348,Z2338,Z3663⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z7099,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,(R u96 Z1561 96),(R Z2626 u119 119),Z3995⟩,⟨⟨(R Z775 u80 80),(R (R Z7526 u34 34) u98 98),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1871,(R Z3048 u121 121),Z4247⟩,⟨⟨Z1095,(R (R Z7753 u34 34) u98 98),Z1095,Z1095⟩,(R (R Z2109 u9 9) u57 57),Z3375,Z4583⟩⟩,⟨⟨⟨Z247,(R (R Z6846 u34 34) u98 98),Z247,Z247⟩,Z1403,(R u112 Z2386 112),Z3719⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7163 u55 55) u119 119),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u96 Z1606 96),(R u49 Z2687 49),Z4063⟩,⟨⟨(R Z934 u81 81),Z7565,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1960,Z3105,Z4335⟩,⟨⟨Z1147,Z7770,Z1147,Z1147⟩,Z2189,Z3446,Z4643⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6922 u34 34) u98 98),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1451 96),(R u112 Z2433 112),Z3823⟩,⟨⟨Z600,(R (R Z7353 u34 34) u98 98),Z600,Z600⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2864 u55 55) u64 64),Z4147⟩,⟨⟨Z989,Z7611,Z989,Z989⟩,Z2018,Z3189,Z4391⟩,⟨⟨(R u32 Z1215 32),(R (R Z7814 u55 55) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2234,Z3512,Z4705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1229 96),Z7821,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2240,Z3538⟩,⟨⟨Z309,Z6963,Z309,Z309⟩,Z1463,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3847⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R (R (R Z7358 u34 34) u55 55) u98 98) u119 119),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R (R Z1789 u3 3) u51 51),(R (R Z2891 u119 119) u128 128),Z4161⟩,⟨⟨Z1010,(R (R Z7619 u55 55) u119 119),Z1010,Z1010⟩,(R Z2027 u119 119),(R Z3208 u128 128),Z4407⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5292,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u89 (R Z1304 u81 81) 89) u121 121),Z2292,Z3619⟩,⟨⟨(R Z377 u16 16),(R (R Z7033 u55 55) u119 119),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1534 32),(R u113 Z2552 113),Z3875⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R (R Z7491 u34 34) u98 98),(R (R (R Z720 u74 74) u77 77) u80 80),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,Z1850,Z3006,Z4221⟩,⟨⟨Z1035,(R (R Z7742 u34 34) u98 98),Z1035,Z1035⟩,(R u112 Z2065 112),Z3323,Z4501⟩⟩,⟨⟨⟨Z189,(R (R Z6808 u34 34) u98 98),Z189,Z189⟩,(R Z1382 u25 25),(R Z2347 u77 77),Z3680⟩,⟨⟨(R u10 Z475 10),(R (R Z7131 u34 34) u98 98),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u32 Z1579 32),Z2648,Z4017⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z7532,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R Z1919 u69 69),(R Z3077 u64 64),Z4277⟩,⟨⟨(R u85 Z1122 85),(R (R Z7758 u34 34) u98 98),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2133 u121 121),Z3399,Z4607⟩⟩,⟨⟨⟨(R Z268 u2 2),Z6863,(R Z268 u2 2),(R Z268 u2 2)⟩,(R u32 Z1419 32),Z2401,Z3761⟩,⟨⟨Z557,(R (R Z7310 u34 34) u98 98),Z557,Z557⟩,(R u96 Z1644 96),Z2749,Z4093⟩,⟨⟨Z967,(R (R Z7591 u34 34) u98 98),Z967,Z967⟩,(R Z1975 u98 98),(R Z3130 u57 57),Z4349⟩,⟨⟨(R u85 Z1177 85),(R (R Z7793 u55 55) u119 119),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2211,Z3489,Z4656⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4731,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u96 Z1238 96),(R (R Z7845 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2253 48),Z3564⟩,⟨⟨(R Z326 u3 3),Z6970,(R Z326 u3 3),(R Z326 u3 3)⟩,(R u85 Z1501 85),(R u112 Z2477 112),Z3855⟩,⟨⟨(R u13 Z627 13),(R (R Z7366 u55 55) u119 119),(R u13 Z627 13),(R u13 Z627 13)⟩,Z1809,Z2965,Z4179⟩,⟨⟨Z1017,(R (R Z7628 u55 55) u119 119),Z1017,Z1017⟩,(R u48 Z2035 48),(R (R Z3236 u55 55) u64 64),Z4419⟩⟩,⟨⟨⟨Z141,(R (R Z6727 u55 55) u119 119),Z141,Z141⟩,(R u10 Z1327 10),(R u13 Z2313 13),Z3647⟩,⟨⟨Z385,Z7082,Z385,Z385⟩,(R u96 Z1548 96),(R Z2574 u98 98),Z3954⟩,⟨⟨(R u13 Z735 13),(R (R Z7497 u55 55) u119 119),(R u13 Z735 13),(R u13 Z735 13)⟩,Z1854,(R (R Z3025 u51 51) u57 57),Z4231⟩,⟨⟨Z1041,(R (R Z7746 u34 34) u98 98),Z1041,Z1041⟩,(R u112 Z2073 112),Z3328,Z4533⟩⟩,⟨⟨⟨Z193,(R (R Z6839 u34 34) u98 98),Z193,Z193⟩,Z1394,(R u48 Z2363 48),Z3699⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z7141 u55 55) u119 119),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R u96 Z1599 96),Z2670,Z4025⟩,⟨⟨Z921,Z7543,Z921,Z921⟩,Z1924,Z3088,Z4296⟩,⟨⟨(R u85 Z1127 85),(R (R (R (R Z7763 u34 34) u55 55) u98 98) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2157 u34 34),Z3420,Z4617⟩⟩,⟨⟨⟨Z287,Z6873,Z287,Z287⟩,(R u32 Z1431 32),(R u48 Z2409 48),Z3767⟩,⟨⟨Z562,Z7315,Z562,Z562⟩,(R u96 Z1652 96),Z2776,Z4107⟩,⟨⟨Z980,(R (R Z7595 u34 34) u98 98),Z980,Z980⟩,(R Z1998 u55 55),(R (R Z3153 u117 117) u121 121),Z4361⟩,⟨⟨(R Z1199 u119 119),(R (R Z7804 u55 55) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2219,Z3498,Z4671⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4984,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u96 Z1245 96),(R u112 Z2274 112),Z3577⟩,⟨⟨(R Z347 u69 69),(R (R Z6996 u34 34) u98 98),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u89 (R u85 Z1510 85) 89),(R u49 Z2501 49),Z3860⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z7376,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,Z1814,Z2988,Z4197⟩,⟨⟨Z1023,(R (R Z7734 u34 34) u98 98),Z1023,Z1023⟩,(R u48 Z2044 48),(R Z3260 u128 128),Z4449⟩⟩,⟨⟨⟨Z161,(R (R Z6769 u34 34) u98 98),Z161,Z161⟩,(R u89 Z1338 89),Z2329,Z3654⟩,⟨⟨(R Z403 u80 80),Z7092,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1558 96),(R u113 Z2615 113),Z3981⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7523 u34 34) u98 98),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1867 u98 98),Z3044,Z4241⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R (R (R Z7750 u34 34) u55 55) u98 98) u119 119),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2105 u9 9),Z3351,Z4569⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),(R (R Z6843 u34 34) u98 98),(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,(R u89 Z1400 89),(R u112 Z2377 112),Z3706⟩,⟨⟨Z522,(R (R Z7154 u55 55) u119 119),Z522,Z522⟩,(R u96 Z1603 96),Z2679,Z4045⟩,⟨⟨(R Z931 u81 81),(R (R Z7557 u55 55) u119 119),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1954,(R Z3101 u128 128),Z4311⟩,⟨⟨(R u85 Z1131 85),(R (R Z7767 u34 34) u98 98),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R Z2186 u74 74) u98 98),Z3439,Z4629⟩⟩,⟨⟨⟨Z293,(R (R Z6880 u55 55) u119 119),Z293,Z293⟩,(R u96 Z1445 96),(R u112 Z2430 112),Z3774⟩,⟨⟨(R u10 Z567 10),Z7319,(R u10 Z567 10),(R u10 Z567 10)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2783 u117 117),Z4121⟩,⟨⟨(R Z985 u81 81),Z7607,(R Z985 u81 81),(R Z985 u81 81)⟩,Z2010,Z3166,Z4385⟩,⟨⟨(R u32 Z1209 32),Z7809,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2229,Z3506,Z4693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5202,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u89 Z1286 89),(R u112 Z2281 112),Z3615⟩,⟨⟨(R Z352 u69 69),Z7010,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1530 32),(R u113 Z2513 113),Z3868⟩,⟨⟨(R u13 (R u10 Z676 10) 13),(R (R Z7388 u55 55) u119 119),(R u13 (R u10 Z676 10) 13),(R u13 (R u10 Z676 10) 13)⟩,Z1828,(R Z2996 u121 121),Z4209⟩,⟨⟨Z1028,(R (R Z7738 u34 34) u98 98),Z1028,Z1028⟩,(R u48 Z2050 48),Z3319,Z4485⟩⟩,⟨⟨⟨Z180,(R (R Z6796 u34 34) u98 98),Z180,Z180⟩,(R Z1359 u74 74),(R Z2343 u77 77),Z3665⟩,⟨⟨(R u65 Z447 65),(R (R Z7103 u55 55) u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1573 32),Z2628,Z4007⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z7527 u34 34) u55 55) u98 98) u119 119),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1894,(R Z3049 u121 121),Z4249⟩,⟨⟨Z1114,(R (R Z7754 u34 34) u98 98),Z1114,Z1114⟩,Z2110,Z3382,Z4587⟩⟩,⟨⟨⟨Z261,(R (R Z6847 u34 34) u98 98),Z261,Z261⟩,Z1411,(R u112 Z2387 112),Z3721⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7167 u55 55) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1607 96),(R u49 Z2698 49),Z4067⟩,⟨⟨Z936,Z7566,Z936,Z936⟩,Z1970,Z3108,Z4337⟩,⟨⟨Z1148,(R (R Z7772 u55 55) u119 119),Z1148,Z1148⟩,Z2203,Z3447,Z4645⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6925,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1452 96),(R u112 Z2434 112),Z3826⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z7354 u34 34) u98 98),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2865 u55 55) u64 64),Z4151⟩,⟨⟨Z992,Z7613,Z992,Z992⟩,Z2021,Z3191,Z4397⟩,⟨⟨(R u32 Z1216 32),Z7816,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2236,Z3528,Z4707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18608 ok18608)
