import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s9737 : Store4 := (node (node (node (node (node (lf 2113542) (lf 1761367) (lf 2113542) (lf 2113542)) (node (lf 118759605084296) (lf 136355549839528) (lf 118759605084296) (lf 118759605084296)) (node (lf 11879653521) (lf 3326259) (lf 11879653521) (lf 11879653521)) (node (lf 1026932878649892996) (lf 137448349712396) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 9740205152083120300038) (lf 16711884953) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 87421577519247) (lf 9298276040563618513108) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515703) (lf 3342675) (lf 1515703) (lf 1515703)) (node (lf 1663051) (lf 115458787917846) (lf 1663051) (lf 1663051))) (node (node (lf 7527046280383705464964) (lf 9224371956933029675162) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879653541) (lf 139105067245789) (lf 11879653541) (lf 11879653541)) (node (lf 138001528610971) (lf 8043591150937750011934) (lf 138001528610971) (lf 138001528610971)) (node (lf 14027448523) (lf 137453047332946) (lf 14027448523) (lf 14027448523))) (node (node (lf 936845489248239752) (lf 1827033) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 96768634421388) (lf 3244303) (lf 96768634421388) (lf 96768634421388)) (node (lf 17114325167) (lf 137448081276936) (lf 17114325167) (lf 17114325167)) (lf 185823505596499))) (node (node (node (lf 9799024772) (lf 14967038163) (lf 9799024772) (lf 9799024772)) (node (lf 50031738724379) (lf 16846250187) (lf 50031738724379) (lf 50031738724379)) (node (lf 20535787574) (lf 3440961) (lf 20535787574) (lf 20535787574)) (node (lf 1687752) (lf 1163278) (lf 1687752) (lf 1687752))) (node (node (lf 900812294652502148) (lf 67626072694811) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 999903581552459918) (lf 139654621708502) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12416639157) (lf 3252619) (lf 12416639157) (lf 12416639157)) (node (lf 981897982156300426) (lf 1261594) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 113810124972175) (lf 14832804045) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450153) (lf 3162371) (lf 1450153) (lf 1450153)) (node (lf 12685107373) (lf 76974940848136) (lf 12685107373) (lf 12685107373)) (node (lf 14966972559) (lf 9224110709665224228886) (lf 14966972559) (lf 14966972559))) (node (node (lf 115459056910483) (lf 1777873) (lf 115459056910483) (lf 115459056910483)) (node (lf 3288719375) (lf 3522847) (lf 3288719375) (lf 3288719375)) (node (lf 1548473) (lf 7453367386077380771848) (lf 1548473) (lf 1548473)) (lf 1089988771796639890))) (node (node (node (lf 11074117765) (lf 1761431) (lf 11074117765) (lf 11074117765)) (node (lf 102815008776339) (lf 16174940336) (lf 102815008776339) (lf 102815008776339)) (node (lf 7852171301) (lf 3342661) (lf 7852171301) (lf 7852171301)) (node (lf 14027399365) (lf 82472901722126) (lf 14027399365) (lf 14027399365))) (node (node (lf 13624254603) (lf 138003542139083) (lf 13624254603) (lf 13624254603)) (node (lf 160532187676709) (lf 139654218825910) (lf 160532187676709) (lf 160532187676709)) (node (lf 12416524441) (lf 3244411) (lf 12416524441) (lf 12416524441)) (node (lf 1679437) (lf 115461874925636) (lf 1679437) (lf 1679437))) (node (node (lf 927828394321764490) (lf 6376087583) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 19998916652) (lf 3260675) (lf 19998916652) (lf 19998916652)) (node (lf 12684992669) (lf 6051171642093026263048) (lf 12684992669) (lf 12684992669)) (node (lf 16174948559) (lf 137449020801046) (lf 16174948559) (lf 16174948559))) (node (node (lf 10256632915856673923078) (lf 1990891) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819226767) (lf 3326245) (lf 12819226767) (lf 12819226767)) (node (lf 1613893) (lf 9002920909869565952008) (lf 1613893) (lf 1613893)) (lf 134705007206611))) (node (node (node (lf 1006706695) (lf 14564384921) (lf 1006706695) (lf 1006706695)) (node (lf 121508719730843) (lf 2056435) (lf 121508719730843) (lf 121508719730843)) (node (lf 134153036538020) (lf 3162451) (lf 134153036538020) (lf 134153036538020)) (node (lf 1777865) (lf 134149948997646) (lf 1777865) (lf 1777865))) (node (node (lf 86321394720901) (lf 138003676356811) (lf 86321394720901) (lf 86321394720901)) (node (lf 1425576) (lf 1702429936633724986) (lf 1425576) (lf 1425576)) (node (lf 483355) (lf 6641539521041959993372) (lf 483355) (lf 483355)) (node (lf 112713566560397) (lf 1654858) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 9346855575561) (lf 14967038111) (lf 9346855575561) (lf 9346855575561)) (node (lf 3020201997) (lf 3350935) (lf 3020201997) (lf 3020201997)) (node (lf 17114325179) (lf 111059801817096) (lf 17114325179) (lf 17114325179)) (node (lf 14027399313) (lf 137452107808836) (lf 14027399313) (lf 14027399313))) (node (node (lf 963870386419859607) (lf 1876133) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11879702673) (lf 3162419) (lf 11879702673) (lf 11879702673)) (node (lf 178126521466949) (lf 111060070252556) (lf 178126521466949) (lf 178126521466949)) (lf 1098999269854716114)))) (node (node (node (node (lf 1138821) (lf 14564384979) (lf 1138821) (lf 1138821)) (node (lf 1269787) (lf 131956697792680) (lf 1269787) (lf 1269787)) (node (lf 168229171806260) (lf 3359031) (lf 168229171806260) (lf 168229171806260)) (node (lf 1026937276696404100) (lf 134149814779916) (lf 1026937276696404100) (lf 1026937276696404100))) (node (node (lf 110510650499205) (lf 1794139) (lf 110510650499205) (lf 110510650499205)) (node (lf 105014032031887) (lf 9298276040563618513076) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292311) (lf 3539291) (lf 12819292311) (lf 12819292311)) (node (lf 181424653697099) (lf 1228822) (lf 181424653697099) (lf 181424653697099))) (node (node (lf 7527046286980775231620) (lf 14832853205) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416524453) (lf 139105067245757) (lf 12416524453) (lf 12416524453)) (node (lf 137451571470490) (lf 9150422816960100646942) (lf 137451571470490) (lf 137451571470490)) (node (lf 14027448463) (lf 1998964) (lf 14027448463) (lf 14027448463))) (node (node (lf 10403111059) (lf 1827025) (lf 10403111059) (lf 10403111059)) (node (lf 103365905588364) (lf 3211543) (lf 103365905588364) (lf 103365905588364)) (node (lf 1441185969646010416) (lf 6051207670890045292552) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 120410953392339))) (node (node (node (lf 9463472261) (lf 1761491) (lf 9463472261) (lf 9463472261)) (node (lf 50031738740763) (lf 16779141322) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 3178821) (lf 1482805) (lf 1482805)) (node (lf 1753288) (lf 134149948997646) (lf 1753288) (lf 1753288))) (node (node (lf 900812294652559497) (lf 67626072629275) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1351717) (lf 139654621708470) (lf 1351717) (lf 1351717)) (node (lf 12416639129) (lf 3424633) (lf 12416639129) (lf 12416639129)) (node (lf 1053955576194228362) (lf 134150754304026) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 113811198713999) (lf 16980353237) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515689) (lf 3195139) (lf 1515689) (lf 1515689)) (node (lf 12685058221) (lf 76974940848136) (lf 12685058221) (lf 12685058221)) (node (lf 999913480378728590) (lf 7453367393773962166294) (lf 999913480378728590) (lf 999913480378728590))) (node (node (lf 1237015) (lf 122060556402896) (lf 1237015) (lf 1237015)) (node (lf 4228243471) (lf 3178789) (lf 4228243471) (lf 4228243471)) (node (lf 1548465) (lf 107761266884616) (lf 1548465) (lf 1548465)) (lf 1089990970954113170))) (node (node (node (lf 13221601413) (lf 5973401625) (lf 13221601413) (lf 13221601413)) (node (lf 8043618171440365453450) (lf 2007283) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 134702859460773) (lf 3244363) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564270277) (lf 90169483231246) (lf 14564270277) (lf 14564270277))) (node (node (lf 10403045515) (lf 121510733373595) (lf 10403045515) (lf 10403045515)) (node (lf 1026919682631073957) (lf 1693419988130136120) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16711622809) (lf 3383707) (lf 16711622809) (lf 16711622809)) (node (lf 51132458688581) (lf 1605700) (lf 51132458688581) (lf 51132458688581))) (node (node (lf 927837190414786698) (lf 14967070935) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 19998916654) (lf 3293443) (lf 19998916654) (lf 19998916654)) (node (lf 9298010295745849426076) (lf 78074452492296) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14027432137) (lf 107762474844186) (lf 14027432137) (lf 14027432137))) (node (node (lf 10256777044239291965446) (lf 16242262244) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104465417232526) (lf 3244331) (lf 104465417232526) (lf 104465417232526)) (node (lf 1459212463857270853) (lf 137448081276936) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 134704738771141))) (node (node (node (lf 1543577607) (lf 14564368585) (lf 1543577607) (lf 1543577607)) (node (lf 1302559) (lf 1990867) (lf 1302559) (lf 1302559)) (node (lf 1499191) (lf 3227987) (lf 1499191) (lf 1499191)) (node (lf 1646729) (lf 137448483930126) (lf 1646729) (lf 1646729))) (node (node (lf 95117487743109) (lf 138003407855819) (lf 95117487743109) (lf 95117487743109)) (node (lf 1491112) (lf 140204578791643) (lf 1491112) (lf 1491112)) (node (lf 1007675) (lf 6862999529118679597084) (lf 1007675) (lf 1007675)) (node (lf 121509793849485) (lf 134153975529546) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 79724190736521) (lf 17114587343) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390243469) (lf 3449251) (lf 97318390243469) (lf 97318390243469)) (node (lf 12819292335) (lf 115457848393736) (lf 12819292335) (lf 12819292335)) (node (lf 1728595) (lf 137453047332946) (lf 1728595) (lf 1728595))) (node (node (lf 963870386419851410) (lf 16443547813) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16174686383) (lf 3227955) (lf 16174686383) (lf 16174686383)) (node (lf 117111747322053) (lf 115458116829196) (lf 117111747322053) (lf 117111747322053)) (lf 1098997070630109380)))) (node (node (node (node (lf 1204357) (lf 1777879) (lf 1204357) (lf 1204357)) (node (lf 32437673631771) (lf 136354744303784) (lf 32437673631771) (lf 32437673631771)) (node (lf 20535754804) (lf 3350935) (lf 20535754804) (lf 20535754804)) (node (lf 1026937276964839556) (lf 9224470992137856385036) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 92919001325701) (lf 67626072694859) (lf 92919001325701) (lf 92919001325701)) (node (lf 999886538786652302) (lf 9150688575524852891828) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564855) (lf 3318163) (lf 1564855) (lf 1564855)) (node (lf 181425459019851) (lf 134150485868566) (lf 181425459019851) (lf 181425459019851))) (node (node (lf 9961593105863934074886) (lf 14832853197) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11342749833) (lf 17114816735) (lf 11342749833) (lf 11342749833)) (node (lf 137451705688218) (lf 7896044232040197341236) (lf 137451705688218) (lf 137451705688218)) (node (lf 14966972619) (lf 2048122) (lf 14966972619) (lf 14966972619))) (node (node (lf 14161207443) (lf 1810649) (lf 14161207443) (lf 14161207443)) (node (lf 103365704188044) (lf 3277079) (lf 103365704188044) (lf 103365704188044)) (node (lf 1564861) (lf 82472499068936) (lf 1564861) (lf 1564861)) (lf 1089990970954121427))) (node (node (node (lf 11074084997) (lf 14430134423) (lf 11074084997) (lf 11074084997)) (node (lf 1270064576834289691) (lf 1040431) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 3825639461) (lf 3227973) (lf 3825639461) (lf 3825639461)) (node (lf 1753294) (lf 137448483930126) (lf 1753294) (lf 1753294))) (node (node (lf 9597722763) (lf 104576584825608357357961242) (lf 9597722763) (lf 9597722763)) (node (lf 160531650773029) (lf 136355683942582) (lf 160531650773029) (lf 160531650773029)) (node (lf 16711622839) (lf 3187075) (lf 16711622839) (lf 16711622839)) (node (lf 1053962173263995018) (lf 1343524) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 113811198828687) (lf 14832803997) (lf 113811198828687) (lf 113811198828687)) (node (lf 1384585) (lf 3227907) (lf 1384585) (lf 1384585)) (node (lf 12685058205) (lf 9002641686692668473352) (lf 12685058205) (lf 12685058205)) (node (lf 14027448525) (lf 107762206408726) (lf 14027448525) (lf 14027448525))) (node (node (lf 47830836387863) (lf 1925349) (lf 47830836387863) (lf 47830836387863)) (node (lf 385039) (lf 3227941) (lf 385039) (lf 385039)) (node (lf 1515697) (lf 9002893888271801679880) (lf 1515697) (lf 1515697)) (lf 1744981))) (node (node (node (lf 13221798021) (lf 14564384981) (lf 13221798021) (lf 13221798021)) (node (lf 8043618172539877081226) (lf 16846332147) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103366442524836) (lf 3293515) (lf 103366442524836) (lf 103366442524836)) (node (lf 1646789) (lf 9224110705267177717774) (lf 1646789) (lf 1646789))) (node (node (lf 13624270987) (lf 138003542139035) (lf 13624270987) (lf 13624270987)) (node (lf 1026915284316102788) (lf 2040053) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1531963) (lf 6862999526919656341528) (lf 1531963) (lf 1531963)) (node (lf 42336231399437) (lf 137452107808836) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 927837191354310794) (lf 14967070927) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1417261) (lf 3318163) (lf 1417261) (lf 1417261)) (node (lf 1564735) (lf 90169080578056) (lf 1564735) (lf 1564735)) (node (lf 14027432081) (lf 137449289236506) (lf 14027432081) (lf 14027432081))) (node (node (lf 118209782161559) (lf 2007269) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702701) (lf 3260715) (lf 11879702701) (lf 11879702701)) (node (lf 178125984563269) (lf 82472767504396) (lf 178125984563269) (lf 178125984563269)) (lf 134705007206597))) (node (node (node (lf 1543626759) (lf 16711885001) (lf 1543626759) (lf 1543626759)) (node (lf 17044242358287) (lf 16846315731) (lf 17044242358287) (lf 17044242358287)) (node (lf 1396149973103861782) (lf 3277139) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14027399365) (lf 107762206408726) (lf 14027399365) (lf 14027399365))) (node (node (lf 112709673787525) (lf 138003407855771) (lf 112709673787525) (lf 112709673787525)) (node (lf 1491118) (lf 140204578791611) (lf 1491118) (lf 1491118)) (node (lf 8254873627) (lf 8043591149838238384156) (lf 8254873627) (lf 8254873627)) (node (lf 1695823) (lf 137452510462026) (lf 1695823) (lf 1695823))) (node (node (lf 97316511015053) (lf 14966972575) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915460010125) (lf 3547567) (lf 103915460010125) (lf 103915460010125)) (node (lf 17114325175) (lf 1114120) (lf 17114325175) (lf 17114325175)) (lf 185823237144659)) (node (node (lf 118757524684936) (lf 16711753897) (lf 118757524684936) (lf 118757524684936)) (node (lf 11879686289) (lf 3277107) (lf 11879686289) (lf 11879686289)) (node (lf 112713432342661) (lf 1146892) (lf 112713432342661) (lf 112713432342661)) (lf 1098999269653364932)))) (node (node (node (node (lf 1204363) (lf 14564384919) (lf 1204363) (lf 1204363)) (node (lf 50029859676187) (lf 136355549610152) (lf 50029859676187) (lf 50029859676187)) (node (lf 20535787572) (lf 3375425) (lf 20535787572) (lf 20535787572)) (node (lf 14430101705) (lf 82472901722126) (lf 14430101705) (lf 14430101705))) (node (node (lf 110512261243017) (lf 50033349713947) (lf 110512261243017) (lf 110512261243017)) (node (lf 999903581552459926) (lf 16711868599) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1499287) (lf 3285391) (lf 1499287) (lf 1499287)) (node (lf 129207314800843) (lf 137449020801046) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 9961593105864873598982) (lf 16980353243) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1384613) (lf 140204511576254) (lf 1384613) (lf 1384613)) (node (lf 12685107381) (lf 8043618184630142189620) (lf 12685107381) (lf 12685107381)) (node (lf 13893197967) (lf 137455329034356) (lf 13893197967) (lf 13893197967))) (node (node (lf 14161240211) (lf 1810641) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 3277083) (lf 1433647) (lf 1433647)) (node (lf 1564849) (lf 9002686722688942260232) (lf 1564849) (lf 1564849)) (lf 981902380739747986))) (node (node (node (lf 13221568645) (lf 1827031) (lf 13221568645) (lf 13221568645)) (node (lf 87421711769747) (lf 8523472943) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074917) (lf 3293509) (lf 4094074917) (lf 4094074917)) (node (lf 1646665) (lf 6051207674188580175886) (lf 1646665) (lf 1646665))) (node (node (lf 10403029131) (lf 138003542139091) (lf 10403029131) (lf 10403029131)) (node (lf 160532187643941) (lf 139654621479094) (lf 160532187643941) (lf 160532187643941)) (node (lf 12416622761) (lf 3219847) (lf 12416622761) (lf 12416622761)) (node (lf 1053962173398212746) (lf 111063828348996) (lf 1053962173398212746) (lf 1053962173398212746))) (node (node (lf 783713206245908618) (lf 16980353229) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 19998818348) (lf 3252619) (lf 19998818348) (lf 19998818348)) (node (lf 16980091061) (lf 78074452492296) (lf 16980091061) (lf 16980091061)) (node (lf 14027448521) (lf 111060741341206) (lf 14027448521) (lf 14027448521))) (node (node (lf 47832447000599) (lf 1990885) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702671) (lf 3309861) (lf 11879702671) (lf 11879702671)) (node (lf 104466222612656) (lf 111059801817096) (lf 104466222612656) (lf 104466222612656)) (lf 64327135158341))) (node (node (node (lf 882795696314450053) (lf 14564384969) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103914386186381) (lf 16443662547) (lf 103914386186381) (lf 103914386186381)) (node (lf 134152768102564) (lf 3342667) (lf 134152768102564) (lf 134152768102564)) (node (lf 1712329) (lf 111060204470286) (lf 1712329) (lf 1712329))) (node (node (lf 13624369291) (lf 138003676356819) (lf 13624369291) (lf 13624369291)) (node (lf 1026919682362613892) (lf 2056315) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 516155) (lf 7822230218754297856024) (lf 516155) (lf 516155)) (node (lf 114912724082829) (lf 115462277578826) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 1187857) (lf 14967038159) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 3326211) (lf 3288703013) (lf 3288703013)) (node (lf 12819325111) (lf 107761266884616) (lf 12819325111) (lf 12819325111)) (node (lf 16174948553) (lf 111063828348996) (lf 16174948553) (lf 16174948553))) (node (node (lf 819742003801809042) (lf 1876165) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11879702697) (lf 3309867) (lf 11879702697) (lf 11879702697)) (node (lf 178126521434181) (lf 107761535320076) (lf 178126521434181) (lf 178126521434181)) (lf 990910679573217476))) (node (node (node (lf 1122313) (lf 14564270233) (lf 1122313) (lf 1122313)) (node (lf 10551960982613777399830) (lf 139104664330421) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416639127) (lf 3293523) (lf 12416639127) (lf 12416639127)) (node (lf 13490495625) (lf 111060741341206) (lf 13490495625) (lf 13490495625))) (node (node (lf 7526974222789667537028) (lf 138003407790235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1384489) (lf 9298289549712696230074) (lf 1384489) (lf 1384489)) (node (lf 138001394393243) (lf 6862999530218191224862) (lf 138001394393243) (lf 138001394393243)) (node (lf 5302214671) (lf 1720402) (lf 5302214671) (lf 5302214671))) (node (node (lf 936845489248256136) (lf 1827037) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103365905588388) (lf 3211529) (lf 103365905588388) (lf 103365905588388)) (node (lf 12819226783) (lf 134149546344456) (lf 12819226783) (lf 12819226783)) (lf 185823505580115)) (node (node (lf 118759605084310) (lf 136355549839560) (lf 118759605084310) (lf 118759605084310)) (node (lf 16174686381) (lf 3309875) (lf 16174686381) (lf 16174686381)) (node (lf 1026937276964864197) (lf 134149814779916) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1098999269854716100)))))
set_option maxRecDepth 524288 in
private def p9737 : Prog := (q (q (ReplayFast.packedGroup 6 0xd420d6c26d000e08620d5c1ad047208c40d541af803a03b40d14187830e07f2046c2df011906b60d781b703590d1e0358082843f0b5c0bbc321062205da0bcc179043e077a041c08300d10d16156815d82ba0f920ccc199068308140c5421987ea071c10c404180820fa219fc27907590cee09d80d286730efc19ac06507450c3e1df806707510c0613a83c285f7097405342f983de0f0a175c1ef06fd02b60678301015902fe05f80b8854f0b4c187423f847e06ba143c2d101a5034617b80d084c30ea403183a284bf049c05d41518642077a005c05b000a001c0a8800a8407057c05341bb842a07da057c3e905f20bec17583dd015e0c04069418781ca033405c80bb054e061a0bbc41102ed06ae018808b04d607040d541b7838a022a0abc161055504c60ab816e811706dc0dd4089819a02ea043c26f026102160438085067202241a0408581160212043c33b068e021c19f4131840603740f4411f823e04c405d41ff84be09840ff406d868a0cfc0368334830f061c2138286871704441c54287830e10241434429840606640c5442781f60a1a212c2d905ce0412210c11102090fb60cc826a8633089c09c83ec861f0bbc17f8105815e02fc18c810480df01bc0824265848609aa0fec19b031507ee0fe826503f509ee18783e8837706ec135421f8446087a10cc219035d087e0d881ac825700c4095416980621082099c27902d101fe099807e804f087c013411384f6044c059441b824e02f20b6c16d02d6045219ec21103150216042833c83eb0a6c10581ea830b09d415a8280825706e4009841b035a06140c04029819a02ec0148285025601fa056c0d9015907ce0f981f504d5108e0c581cf0319052e0a58114862700640df8312884306e40d4441f84160632141c19504ee0a0a20bc2b505450af615e82c6825f04bc09480ba83c308a40f040e583360622070c0e102d6039206ec21b042a062a06dc0db01ba05ba1fac035038e06aa185c28907e9031609180bc801b03140068279081e02dc20b80bb02b604a4185412d818e04b405d4219831206341298218880f08942034419816a052c05b43e584b60b1a098c13100ed0886112822084b3033405c4219842e08620d2c1bf034908860d283e503c105a60638284828b0964052407f844201fa07ec2110319017e021803f01fa017a0a1c0cb024202ea08cc14302ca051208bc11902d2045a168c0e705a100b60d281bd08320632005c00b0059107601a8054807b00f4030441b806206e40d54417801a105a20cc20103c1105e06280b485ab0b54069441581f60a42209c0f301ee02ea054c15f0151009e0138131010103e607c806087c3039c1f040a3814603c402a4319823602ea170c0c7081e02ec073811b05c108f611e806706310c3605380548617052c07a816e857f104c067429f852a0a7c15f41a385aa033a0b9c173061a0bb40d181bd0616063207fc0ff0521104e06a80b483a307440c443df80220f7a0b9c173031e062c185c201061510460ee818f0402062a207c0c701710b4616880bc833f04e41704183833e060a206c0fb081108de10683f70316073c11b440b80360b3211bc18b063206641174001859a00041768236861f0f9c02c4251832e06220a8c03f01ea054406f409f84a2027a182c2f702eb0c3c18a8175046f0c140d1422f845e08dc1354319853a07aa185c1dd06360c64176830b03460c140b94001800205d2204c1d10521101e0d283e503bd101606480b887f70a541fd440383220622200c1950311060e007818287ff06540c543ef8306060410a83eb849209aa1f1c27704e50006185800082830064169413f827e05040b740c1818202e21f0c11b01790cbe0d28201037a0632174c2270312062c0de8201034a0f94174432d80360b4a193c11b059f02f405d80e7017e0b3a183c22705d204e418d83ef07ba046c06980e701790c160c781bd03110b3e16780ce8163041419680b0860302fc07380b885fb089c09c81a502120b9c18b42e9844e078216bc30505ad0b9e182830085bf0c9c17342c9865e0b7a000c2c900010b5e16b800085970b2c0004163860e058a170c10905bb034c020c3eb05f900b6016805b00810b4608d810880b30b44000404580b20112122c2b907c20782047c03f011e013a116c09d003a011c00083e305c108660e9824504d501d603a812b0431027e04f822d05ba0ba21fec0310351086610c807e87f709d41394333801e0fea16dc2db02c50c0e1998302864700d400442dd85ba0c8a1fdc19f03010fe60088008864b00c4004430f864a0c3a18ec1e100020c7419382d087ef08340c6430980ce00cc00442db85b60c220c2c25507ee090c122818487ef073c0c9826a865704ec08442db85b60caa171c32f05c5060e13b818287eb0a6413943eb864e0bd21f2c2ed06350ca619482e087c30c6c198c32906610b9619382e486270f940d242cd859a0002179c02d07d50b5617b82d380020b5416942f1834a0f8406942ed86520c4a167c2f3015a0b3c17642d985b20bc21f9c013037206121f6c10707da077a18fc325063d0fc6193831c87df078408483ed863e0c9417f43eb80260022196c2f905d70cb417543e98222041a1f3c32705f90f96000831307c70ca416643e185ee0c56192831486170cb418543df805a00221eec32905e5) (ReplayFast.packedGroup 6 0x17a038c11900e202341cd407182720074169809d0596060c17f82e301ce03ac07480b9017a046c03981dd00e20804109810d031606e413e8342811b023402d8175019a0d3a0cac01d036d06060338128827b083421183f700ca08340d083ff039606ec0c0408d827a02320c2c1c3080505a6162815c82af065417440fb853a0a24139800b047607d2064c29901f60ad413a80c9020203f2088c0ef0809020608880808007000c0b44121856a0a4c13b83ff0242065c0a1820f019203f40f9814e8243100405c840d050503f6090816f02ae02f207dc0b9030a0ad413a80fb01f907260a78115035504a614d8128838b07341f541b98222043c12241a3827604e41ea419387fe100410081bd04410646117823e830307ac0f3829703fd05fe14d81810451004e08b8152800b0014009832482cf099c13481f9032205fc0e68402824b083c09240f980a6018407c81670619063621183ed0315056600c81a28257006416a4101852a0b0c15140878016082c04340238046076403040dd82ce040202fc1bf01da0bc2002c00b000a001c0dc83f3039204ac1fe833301ba06440e381c500be09aa095c00b0256069c0ac400b84ee002a016c225005a0bdc17f82190675040608081fa828b064c1a040a5828a029412e818c81030064153400b80160eca03dc08100f5057e077812102bd01e613a807882f7086c0bd403d83a600f20e4c013039106ae13a81aa83d3019411b41478536051a0efc279044d053e15a829304ea0a840a781aa83bb04e408141d5800a05a20e7c1d501f1060e09c82d4824b08141354121824a04840b74181841607140e7818a82d306540b4405380a2080c029416d874a0e840f7839c807b008c01e4015802a02d20b5c1c10805048e0b6812282d309dc0c581f70311057e06d813102dd05660c6840302d1051e0028129841607ac0f4818d0846095412180dd04d502a6138818d0562096c0ac82bc806300c40544123828e04a207ec28501fa0a02007c00f03fa060c19980e5042a092412b818104d502c608880d901610316062812302be01da043c26f010e07aa0b2c16502d603ca0ddc255039505ee124817b03a609ac10481ba82d30fcc0ee816881a7089409d840703be0c6c1ee833104c2034a0e7c21d039e09aa0d1c0d90345081e08883c682c3049c108818d031602f405d827d040e0584157419d86aa04441af4181839a06740c041f784ae06040e683ee82b70a240ad4087831a095421181e9010e09920ebc24303ee082c21181d7031908f6105823c84a7003c191423f853a0792118c20b07fd0236115808c808b0114166422d82760b4c17b82ff01a608661f0832a81a30cb4068420785320ab2010c02105920b2a016c31f062a00b2098c0bb01ee02f2094c1290261030607780c083f7013c17d80528103081c040807683c7090c0f181ba83bb090c10a825304d5075e12a826a83a3095c0e54197832e074413f41c983720602022c3290089022e017808a83630a740e4414b839e08b2071c275029500de01b80e28137011c1118135012b026c04a40ff83ae03fa05ac2790169067e14483fa82eb02e405d80e70236067a0b9c07d078d05c615a840f018e04cc0c281970829056e01a821882970a4c20b40e3851208fa06dc12501e202f2055c1db003d020e149826280fb07bc118817680f30a4c0ba401f80f2007c1874079868e020a014c2ff05ee01e200fc0830052020c005801f04e60a4c00d82d705f205da037c1b502e501a616b831d062e0cba00fc01f010600a6035800b000a00a41ae401f803e0f14041805b8276038a00fc0830036002c18582710332036c055801f00d605c403483b900fa0b4c02c800105fe0fc40d881b506fa050c02d815b078607ec17c8111066e01bc0ee405b800a001c0a5805b0229036e06d808284c30a3c15c40db875a002c002840b07ba036a041c06301060982131c2b5016d018e0318026848b0b6c1594175856a05d4151824b03ed09060e3818c80e7007404e807300b1023600e809d011a0162114c345055101ce172807283c304f411481e1048a0c6c1ee828d01a508e607682d480bf093402f422d84ce098c0e982410351089e00280b483570a4c0ba40e38036038a0bac2b50549056e15a815a82bb0a4c15a82a882b70a9415182c103ed03f60cb82908117022c13580f5846606a2014c19b0051038e20582d307ba0bfc14340db881e031c07382be816b031c05a40b7855a0aa40ae818c816b02dc05a8419017602e409780f501c6056c06d40a9851206aa013c0270836013407e825d015102be0df822c809b03f4013804d0835002e00580af04c105860b083e4815f02bc180833f022205d40f7831882f304e41138307040206340de82fd07c20bc2057c175060207bc1dc80af05ce04e41f4833e82eb002c19c40af84da001c190831102f101e609c8286804f049c108833d0176009c03c400b80160cfa056c0d9036a05d417782f70159002e0058301022202ba118c2d905ce1082057c139015d002e005830e845b03b411641c984d608bc0f881e4835b03b4069408f841e07240c6405b812e010a005c279047206b40ed806b00d208c40bb817305ae06c40da801b000a001c1c4837d06ba002c02d808e835b08e41dc81ad0711087e0f7821e847308c400e821e846307bc18041b78036)) (q (ReplayFast.packedGroup 6 0x601080030002006c036801702b6003a00bc161074d003e01080030002006c20780f1004a030400e801702de003c0b0839e801f00840078003081e039c063802302c20dd2011c06f036a0c1406780d502260be200ec021004500060108003004a009c015837906ee0074000402b804e0ecc00283b8804f056c11683c4803f00840b88002803b0ecc0da837c802f007413c801f025a03fc09940098012005a012c00907bd007e061801e804709e4001401f825a0a02003c0ed000d0076061812f0165005e01783f8802707bc0374007837e0112002c1b50001000e00183ad000a001c0c3834f00b6002e0b08386800f0014003838c800b004c0038005030e0084024800b003e01f41b08019009e050402f82cd05ae0bbc17b82ff07520ca41768177020a07b40858017005e012c1de401783560e12005c007000a00941da4005800e061c002800b002704ec0d682f507ce041c084808d021a043c08d801d017a104c167815501ae04741818162801700841ed83730032050416b82ef05fe05dc08281ed021606ac1034005800a04ec0d682f507ce0bdc0c38107021205041f4811b017a02ec09881650196002c1b682b5052603f2005c121033900161da818701da001420081bd0015003e0b0839c800f001c004c1d500120122003c38900920eb4009800f030e03b4003802306ba006402f8239075204d401780170771008e011814105de0bfc082814302160322011c36b069602b41b74007800e01f40408356800f008c1d48027005e001c00c814105ae0b3417b83170652012c1dd402381da04e40958022804f009c0278382801f0eb40c3802b001e013c1be402b833e001a013c34d01b206bc0b083668027004c012c121004209dc1ff840102ce0742011c17902720dc402081ac802f00641668329062606fc111804680270a2414c83e280170df4022835c800f00841ab803d06b5000e0248003000e002605583b2800f001c0ad83ad000600241dc817900fa0ea400583c28013000c003815b030e013406d83d7079a0dac0bc801b0222050c1d4806902de00cc09f82230012004c0494003809207540c28007011e051413580db02b6061c088800302c2050c0b780170752055c1b780250051005e11a813f00e5002e06d80330222050c15a8275004605bc09f810105860534005809305760152009c097002d002e0f681110286038c09f810b053e10941118150800f002c0038027003e0ec2003c0270016001c00980ab00c6061c1d4802902f20da419683ca8027002c00382410402009c055801303c20f4a009c0ab07b1001e013800b000e02ac1da80ab005a0eba003c00b0056023c0e381890482085c00380a300d604440a18125011605bc11980e100a202640d4809102f6093c02b8012804f0754005402381b604440a1814f02dd002e024800b030e008c1d48027005205e41ac8025865a0e7a011c0330012009406d808f058e002c0c383ad006200d401180390076016c1ab803d80fa0d7a01dc173076900e61d3816d01a500d61d7807d00460eea018c2f3006204840c983c7007e0e02018c3bd06b20e7c1bc813b01b20342011c2750085002e1918035038e09040c48217006204640a58027011e036c092807100a6029c005803d004610740d480390076075c123814300ae004c0af4031838e062412080350646023c01881c70312090410b806b0056022c00b4025804a016202ac05703c60572028c03500aa01440e781a88017071c01a800b000a03e2018c16b02fa03d4092400f833200c2005c00f0016094a022c01900890166050811f024e01ea02bc1430391011e04a8046804b049c20d825f00ae04c401280c5014203ca02bc12704be009403b403f81b200fa027c0ed02b1012e0d281bf01da026c0d6404980420efa021c199028600841498083056a01e41558197022a05340918125029e090c049403f864e02c2015c1fd0336039401580888043019402c820b053600840438241051609ca010c12903be04a40ed83390042038402c820b028e0c240948429011e108c0d8811703fa06340c8824b049a0a6c0438273000e036c0388143014e05bc0308153009e04d405480e7023600fc16e8102807f016410581fd0852023c21181b1033a006c16a402180b2082c0a38309075204a4214808f084606c408b81fd083e06440e2818d049a08bc0c5818f000e00fc02180570092017402580df029202140ce8067003602fc01040738132024a038c0ef00e202e2015c0cd04b201d4015406d82760b82015c04b005501660a380b500b101ae0e0825080cb0194094405980b2019e19a812880b302741c9809d00d6016403981290016019c052838d04160a6c05b841f02fe09cc03f81a7023207940f88117071604ec036409d80e604a4033801d034608e2046c13b047101ce07d805980b204a4033806507520f3c1cb801d00bf03b40c1405980b2051c05a405980be016411881e903b6061c15b8365079a0e4400c82cd00020ca40d9823901da06fc1898139026e027c0234059830e01cc0ca805907ce08f41d4813905a2060a039c1a1047a0ea409c80af030e0d4c00d827b0732082c20f842302d2072a038c0f701b9017e09e81810752017c03883c9071e08b40ba8019019a0d8a038c0af072a08b40ba801b019a0d4202fc0a500e20e1c1e881390456) (q (ReplayFast.packedGroup 2 0xd6c0088349003e01b41af836100260c2c1ac40018042000c00a8021000600041d8816104f202d41d0801100360dec002805b076e0c2c1e040018002001c00d80190015001e00082d705a600a41d9821f02ee001c00f83aa800f00840018009001e0e24076808d000e01140de83b9006e0f12007c01f05d5) (ReplayFast.packedGroup 0 0x840008003002a003413c80b506ae))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9737 : (runProg 5 (evenMask 217) (s9737,get4 s9737 0) p9737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h50 h51 h54 h57 h67 h74 h83 h85 h89 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u16 := (R (R (R (R Z6213 u10 10) u54 54) u74 74) u118 118)
  have u80 := (R (R (R (R Z6214 u10 10) u54 54) u74 74) u118 118)
  have u64 := (R (R (R (R Z6215 u10 10) u54 54) u74 74) u118 118)
  have u128 := (R (R (R (R Z6216 u10 10) u54 54) u74 74) u118 118)
  have u25 := (R (R (R (R (R Z7243 u10 10) u54 54) u74 74) u89 89) u118 118)
  have u55 := (R (R (R (R (R Z7283 u10 10) u54 54) u74 74) u118 118) u119 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u99 := (R (R (R (R (R Z7260 u10 10) u35 35) u54 54) u74 74) u118 118)
  have u123 := (R (R (R (R (R Z7285 u10 10) u54 54) u59 59) u74 74) u118 118)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s9737 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z2189,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z617 u74 74) u80 80),(R u116 (R Z2676 u115 115) 116),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1244 96),Z3561,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1761 u97 97),(R (R Z6916 u10 10) u74 74),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R Z164 u2 2),(R u112 Z2287 112),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z761,Z2993,Z761,Z761⟩,⟨(R u123 (R u83 Z1395 83) 123),Z3706,(R u123 (R u83 Z1395 83) 123),(R u123 (R u83 Z1395 83) 123)⟩,⟨Z1871,(R (R Z7181 u10 10) u74 74),Z1871,Z1871⟩⟩,⟨⟨Z296,Z2344,Z296,Z296⟩,⟨(R u83 Z1016 83),Z3190,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1508,Z5242,Z1508,Z1508⟩,⟨(R u99 Z2004 99),(R (R Z7277 u10 10) u74 74),(R u99 Z2004 99),(R u99 Z2004 99)⟩⟩,⟨⟨(R Z405 u80 80),(R u112 Z2473 112),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1144 u85 85) u118 118),Z3385,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u96 Z1607 96),(R (R Z6763 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u99 Z2226 99),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z628,(R u113 Z2724 113),Z628,Z628⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z3616,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R (R (R Z7048 u10 10) u54 54) u74 74) u118 118),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R Z191 u67 67),Z2314,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z774 u80 80),(R u123 (R Z3046 u115 115) 123),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1440 96),Z3854,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z1919 u97 97),(R (R (R (R Z7197 u10 10) u54 54) u74 74) u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩⟩,⟨⟨Z335,(R u112 Z2385 112),Z335,Z335⟩,⟨(R u116 (R u83 Z1022 83) 116),Z3317,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨(R u96 Z1547 96),(R (R Z6714 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u99 Z2021 99),Z7319,(R u99 Z2021 99),(R u99 Z2021 99)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R u112 Z2481 112),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1151 21),Z3467,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u96 Z1648 96),Z6840,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2133 u97 97)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u123 (R u99 Z2235 99) 123),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z656,(R (R (R Z2890 u118 118) u119 119) u128 128),Z656,Z656⟩,⟨(R u25 Z1316 25),Z3641,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u99 Z1845 99),(R (R Z7063 u54 54) u118 118),(R u99 Z1845 99),(R u99 Z1845 99)⟩⟩,⟨⟨(R u65 Z227 65),Z2329,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u123 (R Z3051 u115 115) 123),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1456 96),Z3869,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1924,(R (R Z7250 u10 10) u74 74),Z1924,Z1924⟩⟩,⟨⟨(R Z348 u67 67),(R u48 Z2405 48),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z3323,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1559 96),Z6734,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2064 112),(R (R Z7391 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩,⟨⟨(R Z533 u9 9),(R u113 Z2515 113),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u83 Z1191 83),Z3496,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1712,Z6860,Z1712,Z1712⟩,Z2168⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u112 Z2275 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z707,(R u123 (R u113 Z2930 113) 123),Z707,Z707⟩,⟨(R (R Z1358 u74 74) u89 89),Z3697,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R (R Z7164 u54 54) u118 118),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩⟩,⟨⟨Z284,Z2335,Z284,Z284⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R Z3131 u53 53) u57 57),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5060,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨Z1957,(R (R (R (R Z7267 u10 10) u54 54) u74 74) u118 118),Z1957,Z1957⟩⟩,⟨⟨Z354,(R u112 Z2434 112),Z354,Z354⟩,⟨(R u21 Z1101 21),Z3328,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u96 Z1602 96),(R (R Z6756 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2074 112),(R (R Z7762 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R Z563 u67 67),(R u116 (R u113 Z2552 113) 116),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1235 96),Z3553,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6909 u10 10) u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2185 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u99 Z2217 99),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z618,(R u116 (R Z2677 u115 115) 116),Z618,Z618⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z3572,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R Z1762 u97 97),(R (R Z7028 u54 54) u118 118),(R Z1762 u97 97),(R Z1762 u97 97)⟩⟩,⟨⟨Z180,Z2295,Z180,Z180⟩,⟨Z764,Z2994,Z764,Z764⟩,⟨(R u83 Z1403 83),Z3741,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R (R Z7183 u10 10) u54 54) u74 74) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z298,(R u112 Z2375 112),Z298,Z298⟩,⟨(R u83 Z1017 83),Z3191,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5265,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u99 Z2010 99),(R (R (R (R Z7284 u10 10) u54 54) u74 74) u118 118),(R u99 Z2010 99),(R u99 Z2010 99)⟩⟩,⟨⟨(R u65 Z443 65),(R u112 Z2474 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z3424,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z6765,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2110⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u123 (R u99 Z2229 99) 123),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z634,(R (R (R Z2731 u85 85) u118 118) u119 119),Z634,Z634⟩,⟨Z1307,Z3632,Z1307,Z1307⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R Z7050 u10 10) u74 74),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R Z192 u67 67),Z2315,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z883,(R u123 (R Z3047 u115 115) 123),Z883,Z883⟩,⟨(R u96 Z1445 96),Z3860,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z1920 u97 97),(R (R Z7199 u10 10) u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩⟩,⟨⟨Z336,(R u112 Z2386 112),Z336,Z336⟩,⟨(R u116 (R u83 Z1024 83) 116),Z3319,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R u96 Z1556 96),(R (R Z6726 u54 54) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2027 u119 119),Z7354,(R Z2027 u119 119),(R Z2027 u119 119)⟩⟩,⟨⟨Z512,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z512,Z512⟩,⟨(R u21 Z1162 21),Z3488,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u96 Z1649 96),(R (R Z6843 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2135 u97 97)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u48 Z2249 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z669,(R u123 (R u113 Z2921 113) 123),Z669,Z669⟩,⟨Z1351,Z3665,Z1351,Z1351⟩,⟨(R u99 Z1846 99),(R (R Z7090 u54 54) u118 118),(R u99 Z1846 99),(R u99 Z1846 99)⟩⟩,⟨⟨(R u65 Z231 65),Z2330,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z931 u81 81),(R (R Z3075 u59 59) u64 64),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1458 96),Z3881,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z1929,(R (R (R (R Z7252 u10 10) u54 54) u74 74) u118 118),Z1929,Z1929⟩⟩,⟨⟨(R Z349 u67 67),(R u112 Z2428 112),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z3325,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1570,(R (R Z6743 u54 54) u118 118),Z1570,Z1570⟩,⟨(R u112 Z2067 112),(R (R Z7448 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨(R Z538 u9 9),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1198 u85 85) u119 119),Z3521,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6877 u54 54) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2176⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u112 Z2279 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z724,(R u123 (R u113 Z2933 113) 123),Z724,Z724⟩,⟨Z1360,Z3701,Z1360,Z1360⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z7166 u54 54) u118 118),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩⟩,⟨⟨Z285,Z2338,Z285,Z285⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z3145,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5116,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨Z1959,(R (R Z7269 u10 10) u74 74),Z1959,Z1959⟩⟩,⟨⟨Z380,(R u112 Z2435 112),Z380,Z380⟩,⟨Z1133,Z3333,Z1133,Z1133⟩,⟨(R u96 Z1603 96),(R (R Z6757 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2083,(R (R Z7826 u54 54) u118 118),Z2083,Z2083⟩⟩,⟨⟨(R Z564 u67 67),(R u113 Z2557 113),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1236 96),Z3557,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1749,(R (R Z6910 u10 10) u74 74),Z1749,Z1749⟩,(R Z2186 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 (R u99 Z2223 99) 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z621,(R u116 (R Z2678 u115 115) 116),Z621,Z621⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z3613,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z1763 u97 97),Z7035,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨Z181,Z2312,Z181,Z181⟩,⟨(R Z772 u80 80),Z2996,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u123 (R u83 Z1404 83) 123),Z3756,(R u123 (R u83 Z1404 83) 123),(R u123 (R u83 Z1404 83) 123)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7185 u10 10) u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R Z323 u5 5),(R u112 Z2376 112),(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u83 Z1018 83),(R u123 Z3249 123),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5602,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u99 Z2014 99),(R (R (R (R Z7286 u10 10) u54 54) u74 74) u118 118),(R u99 Z2014 99),(R u99 Z2014 99)⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2477 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z3427,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u96 Z1643 96),(R (R Z6774 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2130 u97 97)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u99 Z2230 99),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z644 u5 5) u9 9),(R u55 (R u51 Z2805 51) 55),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u25 Z1309 25),Z3635,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z7052 u10 10) u74 74),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R u65 Z221 65),Z2318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u123 (R Z3049 u115 115) 123),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1446 96),Z3866,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z1922 u97 97),(R (R (R (R Z7210 u10 10) u54 54) u74 74) u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩⟩,⟨⟨Z346,(R u112 Z2387 112),Z346,Z346⟩,⟨(R u116 (R u83 Z1025 83) 116),Z3321,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R u96 Z1557 96),Z6728,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2058 112),(R (R Z7357 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨Z519,(R u113 Z2507 113),Z519,Z519⟩,⟨(R u55 (R u21 Z1164 21) 55),Z3491,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u96 Z1652 96),Z6845,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2136⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u112 Z2269 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z670,(R u113 Z2924 113),Z670,Z670⟩,⟨(R (R Z1354 u74 74) u89 89),Z3668,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z7094,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z2331,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z932 u81 81),(R u123 (R u116 Z3080 116) 123),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1466,Z4980,Z1466,Z1466⟩,⟨Z1931,(R (R Z7256 u10 10) u74 74),Z1931,Z1931⟩⟩,⟨⟨(R Z352 u67 67),(R u112 Z2429 112),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1095,Z3326,Z1095,Z1095⟩,⟨Z1572,(R (R Z6750 u10 10) u74 74),Z1572,Z1572⟩,⟨(R u112 Z2071 112),(R (R Z7482 u54 54) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨Z548,(R u116 (R u113 Z2550 113) 116),Z548,Z548⟩,⟨(R u96 Z1229 96),Z3522,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6901 u10 10) u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2179⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u112 Z2285 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z735,(R u113 Z2936 113),Z735,Z735⟩,⟨(R (R Z1385 u19 19) u59 59),Z3703,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨(R u116 Z1856 116),(R (R Z7178 u10 10) u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩⟩,⟨⟨Z286,Z2340,Z286,Z286⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z3146,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u21 Z1486 21),Z5122,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z1977,(R (R Z7271 u10 10) u74 74),Z1977,Z1977⟩⟩,⟨⟨Z382,(R u112 Z2436 112),Z382,Z382⟩,⟨Z1138,Z3339,Z1138,Z1138⟩,⟨(R u96 Z1605 96),(R (R (R (R Z6759 u10 10) u54 54) u74 74) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R u116 Z2674 116),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1241 96),Z3559,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1751,(R (R (R (R Z6912 u10 10) u54 54) u74 74) u118 118),Z1751,Z1751⟩,(R Z2187 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u99 Z2224 99),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z622,(R u116 (R Z2679 u115 115) 116),Z622,Z622⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z3614,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u99 Z1796 99),(R (R Z7037 u10 10) u74 74),(R u99 Z1796 99),(R u99 Z1796 99)⟩⟩,⟨⟨Z187,Z2313,Z187,Z187⟩,⟨(R Z773 u80 80),(R u123 Z3035 123),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u123 (R u83 Z1406 83) 123),Z3823,(R u123 (R u83 Z1406 83) 123),(R u123 (R u83 Z1406 83) 123)⟩,⟨Z1911,(R (R Z7187 u10 10) u74 74),Z1911,Z1911⟩⟩,⟨⟨(R Z326 u5 5),(R u112 Z2377 112),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u116 (R u83 Z1019 83) 116),(R (R Z3261 u119 119) u128 128),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R u96 Z1546 96),Z5603,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u99 Z2016 99),(R (R Z7291 u10 10) u74 74),(R u99 Z2016 99),(R u99 Z2016 99)⟩⟩,⟨⟨(R u65 Z450 65),(R u112 Z2478 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,Z3446,Z1148,Z1148⟩,⟨(R u96 Z1645 96),Z6776,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2131 u97 97)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u123 (R u99 Z2232 99) 123),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z645,(R u55 Z2807 55),Z645,Z645⟩,⟨(R u25 Z1312 25),Z3639,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z1818,Z7054,Z1818,Z1818⟩⟩,⟨⟨(R u65 Z225 65),Z2327,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u123 (R Z3050 u115 115) 123),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1450 96),Z3868,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z1923 u97 97),(R (R Z7249 u10 10) u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩⟩,⟨⟨(R Z347 u67 67),(R u112 Z2388 112),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z3322,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1558 96),(R (R Z6731 u10 10) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2061 112),(R (R Z7372 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨Z522,(R u113 Z2508 113),Z522,Z522⟩,⟨(R u83 Z1180 83),Z3495,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z6858 u54 54) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2144⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u112 Z2273 112),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z705,(R u113 Z2927 113),Z705,Z705⟩,⟨(R (R Z1357 u74 74) u89 89),Z3670,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R Z7147 u54 54) u118 118),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z2333,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z933 u81 81),Z3105,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u25 (R u21 Z1477 21) 25),Z4984,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨Z1954,(R (R Z7265 u10 10) u74 74),Z1954,Z1954⟩⟩,⟨⟨Z353,(R u112 Z2432 112),Z353,Z353⟩,⟨(R u21 Z1096 21),Z3327,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u96 Z1599 96),(R (R Z6754 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2073 112),(R (R Z7743 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨(R Z559 u67 67),(R u116 (R u113 Z2551 113) 116),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1232 96),Z3524,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6907 u10 10) u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2184 u74 74)⟩⟩,⟨⟨⟨Z141,(R u112 Z2286 112),Z141,Z141⟩,⟨(R Z747 u16 16),Z2991,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u83 Z1394 83),Z3704,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u116 Z1860 116),(R (R Z7180 u10 10) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩⟩,⟨⟨Z295,Z2341,Z295,Z295⟩,⟨Z989,Z3156,Z989,Z989⟩,⟨Z1502,Z5236,Z1502,Z1502⟩,⟨(R u55 Z1993 55),(R (R (R (R Z7273 u10 10) u54 54) u74 74) u118 118),(R u55 Z1993 55),(R u55 Z1993 55)⟩⟩,⟨⟨(R Z404 u80 80),(R u112 Z2472 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1143 u85 85) u118 118),Z3352,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u96 Z1606 96),(R (R Z6761 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R u116 (R Z2675 u115 115) 116),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1242 96),Z3560,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1759 u97 97),(R (R Z6914 u10 10) u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R Z2188 u74 74)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9737 ok9737)
