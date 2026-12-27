import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25663 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 774708756574732316) (lf 2113542) (lf 2113542)) (node (lf 11342749833) (lf 7527109346167288709164) (lf 11342749833) (lf 11342749833)) (node (lf 14832738501) (lf 675618016813301774) (lf 14832738501) (lf 14832738501)) (lf 69827109511255)) (node (node (lf 112711552868493) (lf 1116988376039227438) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 1098956383061966862) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854716114) (lf 909809593067388950) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2105585)) (node (node (lf 10256632915856673923078) (lf 7526956208386795044880) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 104466222637210) (lf 1098986072023400516) (lf 104466222637210) (lf 104466222637210)) (node (lf 14698569883) (lf 1107975676205875236) (lf 14698569883) (lf 14698569883)) (lf 3162411)) (node (node (lf 86440483642843358226989070) (lf 8043537106642709839900) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 46734412161093) (lf 1098953083654127624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777825) (lf 1107996566927294538) (lf 1777825) (lf 1777825)) (lf 3178869))) (node (node (node (lf 1543577607) (lf 774708756708950046) (lf 1543577607) (lf 1543577607)) (node (lf 11879686285) (lf 8043735279319965663286) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 9076536752677232869390) (lf 122609439694991) (lf 122609439694991)) (lf 1144050111280234678)) (node (node (lf 9961593105863934074886) (lf 927841589735833654) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1098981675520925860) (lf 88521021210650) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967038163) (lf 1107967979624972310) (lf 14967038163) (lf 14967038163)) (lf 3178765)) (node (node (lf 3825410071) (lf 7600833256674315042832) (lf 3825410071) (lf 3825410071)) (node (lf 12685058205) (lf 7748263089678137262088) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 882796790993535014) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 270353) (lf 8043591149838238384156) (lf 270353) (lf 270353)) (node (lf 48933166948361) (lf 9076897037348888281096) (lf 48933166948361) (lf 48933166948361)) (lf 16644636840) (lf 3473789))) (node (node (node (lf 9740205143287027277830) (lf 783718705078321192) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 855780697969049742) (lf 747672313591545864) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 9076680867865308987406) (lf 14027448465) (lf 14027448465)) (lf 16980336827)) (node (node (lf 82209907429036952849055752) (lf 963880282359513160) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855785096552431766) (lf 1098968476816801825) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973385241) (lf 909811792090644506) (lf 5973385241) (lf 5973385241)) (lf 3326229)) (node (node (lf 1270064576834273307) (lf 6862900447727854010392) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325111) (lf 675614714251886600) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 9002956955159259398182) (lf 6375989279) (lf 6375989279)) (lf 3293515)) (node (node (lf 810740302977712260) (lf 8043744272225569259548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 50033081294923) (lf 6125057699778824273932) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161132323012656) (lf 810737552788455440))) (node (node (node (lf 10403045515) (lf 819749701120606252) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 88520082178060) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 9076491721079005593622) (lf 133605361377491) (lf 133605361377491)) (lf 16980549821)) (node (node (lf 5704687641) (lf 1135023665269669972) (lf 5704687641) (lf 5704687641)) (node (lf 12416639129) (lf 1107976778603741222) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 9076743924857162055706) (lf 51133398212635) (lf 51133398212635)) (lf 3408159)) (node (node (lf 6241361947) (lf 6198817663272125448220) (lf 6241361947) (lf 6241361947)) (node (lf 1564857) (lf 7453223270889304653832) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 1108000964973576242) (lf 761945) (lf 761945)) (lf 3490139)) (node (node (lf 100067236438178) (lf 9150422816960100646942) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388872717) (lf 1107962482066341900) (lf 44535388872717) (lf 44535388872717)) (lf 1675407239156768852) (lf 774708756306296856)))) (node (node (node (node (lf 1204363) (lf 837759151358033948) (lf 1204363) (lf 1204363)) (node (lf 163831125229612) (lf 8855274920576303972398) (lf 163831125229612) (lf 163831125229612)) (node (lf 8117504253868195217548) (lf 6125012664882062114830) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 66528440148023)) (node (node (lf 7527046280383705464964) (lf 837768497676632116) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187621) (lf 747686058896179222) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 7453367393773962166294) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 100615582834835) (lf 6420169578360718196752) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107771) (lf 1098989370558283850) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 9002893903664964468772) (lf 6241869909) (lf 6241869909)) (lf 3326251)) (node (node (lf 86441664369572614550765582) (lf 7600833263271384809500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178126521434181) (lf 882780301137838088) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990819) (lf 9076897078030818508882) (lf 1990819) (lf 1990819)) (lf 3252619))) (node (node (node (lf 2617434119) (lf 837759151492251678) (lf 2617434119) (lf 2617434119)) (node (lf 846773498580074636) (lf 9371927876426256826426) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465229) (lf 7748380186566983991310) (lf 5436465229) (lf 5436465229)) (lf 13872528070710125068344)) (node (node (lf 113810124972175) (lf 1080963977066709046) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307680295) (lf 1157540563290570778) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716439) (lf 7231862351899992031258) (lf 16577716439) (lf 16577716439)) (lf 3211535)) (node (node (lf 84628054252200188107210760) (lf 7379508356586416799760) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 5682236760618164142088) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 1098969576328544294) (lf 16980353229) (lf 16980353229)) (lf 3522881)) (node (node (lf 1319057) (lf 7822257242551085383708) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 639588116256112652) (lf 14564270277) (lf 14564270277)) (lf 16980222125) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 900812295390167080) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697969049742) (lf 945844441561317384) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948553) (lf 9076707889463073259534) (lf 16174948553) (lf 16174948553)) (lf 139654890143962)) (node (node (lf 114910844559503) (lf 954875282128011340) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974220062870) (lf 1107975679092113444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 1107970178647736346) (lf 14564384981) (lf 14564384981)) (lf 3408153)) (node (node (lf 120407060603027) (lf 7527046284777389129752) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 6051225685288554807304) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 9076897053841562697766) (lf 17114587355) (lf 17114587355)) (lf 3457359)) (node (node (lf 3154452519) (lf 9371927859933582409756) (lf 3154452519) (lf 3154452519)) (node (lf 181425459019851) (lf 738667312084975628) (lf 181425459019851) (lf 181425459019851)) (lf 16174948529) (lf 918823943845543952))) (node (node (node (lf 24740957921293) (lf 954857689941966892) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 693632416597884942) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895442) (lf 7748371183765775745046) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 14093889002893308969022)) (node (node (lf 151738242203672) (lf 1144031964036055126) (lf 151738242203672) (lf 151738242203672)) (node (lf 16711622837) (lf 111061479538738) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287955625000986) (lf 747687701452734500) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522847)) (node (node (lf 121508719730843) (lf 7379409283991684235292) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548473) (lf 9076536749378697986056) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 7748542345840383574084) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440993)) (node (node (lf 22542605918217) (lf 7600977379558972555294) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 7748542315054057996300) (lf 114912724082885) (lf 114912724082885)) (lf 136905641320629) (lf 837759151089598488)))) (node (node (node (node (lf 9463472261) (lf 954852741669879836) (lf 9463472261) (lf 9463472261)) (node (lf 19998916654) (lf 8855392014166615818286) (lf 19998916654) (lf 19998916654)) (node (lf 61028197556239) (lf 9076491716680959082510) (lf 61028197556239) (lf 61028197556239)) (lf 140204444672215)) (node (node (lf 1171471) (lf 954862087988478004) (lf 1171471) (lf 1171471)) (node (lf 4094074917) (lf 945844442500841494) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151126) (lf 9076680872263355498518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211)) (node (node (lf 118209782210711) (lf 7822122127965194256400) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 141303619682414) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 9002920925262728740900) (lf 6241820749) (lf 6241820749)) (lf 3309875)) (node (node (lf 8191075032088930599054) (lf 6862972507520915324956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112163609419908) (lf 909801898902110216) (lf 112163609419908) (lf 112163609419908)) (lf 974887) (lf 3506553))) (node (node (node (lf 22541666164743) (lf 954852741804097566) (lf 22541666164743) (lf 22541666164743)) (node (lf 4228243495) (lf 111061479989322) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 909805195020877838) (lf 5436448841) (lf 5436448841)) (lf 16712114393)) (node (node (lf 927828394321764490) (lf 927843788759089210) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424633159703) (lf 1107974029354909722) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 9002749782979330211866) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408145)) (node (node (lf 972878685320454280) (lf 8043735258429244735504) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 7231763262812585050120) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 882796793812254758) (lf 1826911) (lf 1826911)) (lf 3260741)) (node (node (lf 29140078370853) (lf 9297996768450533867548) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777865) (lf 9002650696090946486284) (lf 1777865) (lf 1777865)) (lf 16913105068) (lf 3506559))) (node (node (node (lf 756688309946753156) (lf 963862690173468712) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288719401) (lf 725162012774154252) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 1098956382189502478) (lf 1728595) (lf 1728595)) (lf 139654218858682)) (node (node (lf 7674638256168252850312) (lf 1144026466477916236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 882796797234806822) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 9002893898167406329882) (lf 14564368585) (lf 14564368585)) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 6862999526919656341528) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325167) (lf 7453178234893030866952) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 1098986069003108402) (lf 14967038111) (lf 14967038111)) (lf 3277139)) (node (node (lf 30239724199943) (lf 8043555122140730982430) (lf 30239724199943) (lf 30239724199943)) (node (lf 119860593524939) (lf 7748380185467472363532) (lf 119860593524939) (lf 119860593524939)) (lf 2023667) (lf 981874338628845584))) (node (node (node (lf 1207006483456327693) (lf 819750800632234030) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879653521) (lf 1157516373229092878) (lf 11879653521) (lf 11879653521)) (node (lf 5704933445) (lf 747680004871340054) (lf 5704933445) (lf 5704933445)) (lf 1153061708849987774)) (node (node (lf 30238650343447) (lf 1144046257687216240) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 8657944626) (lf 1531963) (lf 1531963)) (node (lf 14832853195) (lf 747687705479266340) (lf 14832853195) (lf 14832853195)) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 7895918118056491204636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 7748380183268449107976) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 945863681269973060) (lf 2105567) (lf 2105567)) (lf 3539297)) (node (node (lf 97318121824421) (lf 8043744273325080887326) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980293) (lf 9076743917160580661260) (lf 13758980293) (lf 13758980293)) (lf 139104664330421) (lf 963859940656201752)))) (node (node (node (node (lf 13221601413) (lf 1116982328255512604) (lf 13221601413) (lf 13221601413)) (node (lf 4094009381) (lf 8043618184630142189620) (lf 4094009381) (lf 4094009381)) (node (lf 114912858300559) (lf 7453223274187839537166) (lf 114912858300559) (lf 114912858300559)) (lf 1144050661371822294)) (node (node (lf 43433863553039) (lf 1116991674574110772) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 1107967979624341526) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441748119) (lf 9076707893861119770646) (lf 119311441748119) (lf 119311441748119)) (lf 3514795)) (node (node (lf 963870386419859607) (lf 8043492064049366286352) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107373) (lf 6051162634893771505672) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 9076743930354720194596) (lf 8389369885) (lf 8389369885)) (lf 3522871)) (node (node (lf 1318945) (lf 8043564128240474112028) (lf 1318945) (lf 1318945)) (node (lf 1687752) (lf 9002956938666584981512) (lf 1687752) (lf 1687752)) (lf 16711753897) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 1116982328389730334) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468943) (lf 725162012505718792) (lf 7449468943) (lf 7449468943)) (node (lf 7583965201) (lf 7453367389375915655182) (lf 7583965201) (lf 7583965201)) (lf 17114833139)) (node (node (lf 1187857) (lf 1116994973108994106) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1157532867380150308) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 747682207921127450) (lf 8120901719) (lf 8120901719)) (lf 3522833)) (node (node (lf 50031738724379) (lf 6862891440528599253016) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 9002650693891923230728) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 909818391576526886) (lf 6376087583) (lf 6376087583)) (lf 3490121)) (node (node (lf 99517413531813) (lf 7822338307344378200092) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 693631311784656908) (lf 14564270277) (lf 14564270277)) (lf 62129856700463) (lf 734173610343907344))) (node (node (node (lf 900812294652559497) (lf 1134999476013858856) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288702993) (lf 882794047046451212) (lf 3288702993) (lf 3288702993)) (node (lf 185823505580115) (lf 693636809342795798) (lf 185823505580115) (lf 185823505580115)) (lf 1711438235534327868)) (node (node (lf 14161240211) (lf 1144027565989544014) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 945847189870624806) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 9002920919765170602010) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 8043618171440365453450) (lf 7822257240352062128152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499761) (lf 9076491713382424199176) (lf 499761) (lf 499761)) (node (lf 9371950412022486253726) (lf 1098989367538040882) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424599)) (node (node (lf 10846928735012546469894) (lf 7896017198347805163550) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679437) (lf 882782497342373900) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 1144003925214478352))) (node (node (node (lf 112709673787531) (lf 954858789453594670) (lf 112709673787531) (lf 112709673787531)) (node (lf 168228903354419) (lf 909815644944941070) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704738771141) (lf 747680008897871894) (lf 134704738771141) (lf 134704738771141)) (lf 1056881)) (node (node (lf 30238650327047) (lf 5756068777307456864272) (lf 30238650327047) (lf 30238650327047)) (node (lf 3959840795) (lf 141303619682354) (lf 3959840795) (lf 3959840795)) (node (lf 14967070923) (lf 909817289648783396) (lf 14967070923) (lf 14967070923)) (lf 3424553)) (node (node (lf 34636696870935) (lf 9297870667660967264284) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 882780298319118344) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 945866979804856394) (lf 2105565) (lf 2105565)) (lf 3457393)) (node (node (lf 11879653543) (lf 9371927861033094037534) (lf 11879653543) (lf 11879653543)) (node (lf 13758980237) (lf 5682272792713718054926) (lf 13758980237) (lf 13758980237)) (lf 1135041812513849524) (lf 1134996726496591896))))) (node (node (node (node (node (lf 1138821) (lf 783715955829489692) (lf 1138821) (lf 1138821)) (node (lf 12416524425) (lf 7600977387255553949740) (lf 12416524425) (lf 12416524425)) (node (lf 121509793800333) (lf 9002686725987477143566) (lf 121509793800333) (lf 121509793800333)) (lf 69827109511223)) (node (node (lf 112711552835717) (lf 1135002774548742190) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639475) (lf 1107974028549603342) (lf 3825639475) (lf 3825639475)) (node (lf 1098997070630109380) (lf 945838390623223830) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162371)) (node (node (lf 10256777031044749778950) (lf 7822104113566684741648) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124085) (lf 1157559257807093828) (lf 4094124085) (lf 4094124085)) (node (lf 14698504347) (lf 7453367401470543560740) (lf 14698504347) (lf 14698504347)) (lf 3244331)) (node (node (lf 86441664234464075638292494) (lf 6641602571436743295004) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1459212463857270853) (lf 1107960283043086344) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105553) (lf 9076897073632771997770) (lf 2105553) (lf 2105553)) (lf 3277173))) (node (node (node (lf 2617319431) (lf 783715955963707422) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 8043699252721969889338) (lf 12684992677) (lf 12684992677)) (node (lf 14966972559) (lf 747675606824828942) (lf 14966972559) (lf 14966972559)) (lf 2039929)) (node (node (lf 9961593105864873598982) (lf 954863187500105782) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1499191) (lf 882794047985975322) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 9076897045045469675542) (lf 16577650899) (lf 16577650899)) (lf 3244301)) (node (node (lf 5972893719) (lf 8043555114444149587984) (lf 5972893719) (lf 5972893719)) (node (lf 16980091061) (lf 9002641686692668473352) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 909818389160411174) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 1319071) (lf 8043600157037493141532) (lf 1319071) (lf 1319071)) (node (lf 1477229061658451976) (lf 5682236762817187397644) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 16980517069) (lf 3506557))) (node (node (node (lf 9740205152083120300038) (lf 810740302842593320) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 104465417232550) (lf 88519813251080) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432137) (lf 7748542316153569624078) (lf 14027432137) (lf 14027432137)) (lf 17114751195)) (node (node (lf 79724190736521) (lf 1117002669690388552) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 1098968479837356068) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901705) (lf 945840589646479386) (lf 8120901705) (lf 8120901705)) (lf 3211543)) (node (node (lf 1270064576834289691) (lf 7822131139562495524888) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325103) (lf 7231799291609604079624) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 9076743931454231822374) (lf 8523603999) (lf 8523603999)) (lf 3342667)) (node (node (lf 810742502000967812) (lf 8855419025868775440412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1486237360290627659) (lf 738667308058443788) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1657395039200477232) (lf 819744752043212816))) (node (node (node (lf 13624270987) (lf 900814494413422636) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 1098966829160628236) (lf 11879702701) (lf 11879702701)) (node (lf 133605092909203) (lf 738672805616582678) (lf 133605092909203) (lf 133605092909203)) (lf 2072797)) (node (node (lf 5704687645) (lf 1144030864524427348) (lf 5704687645) (lf 5704687645)) (node (lf 16711622839) (lf 1157560355305472038) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 1098962979259269146) (lf 52232909905995) (lf 52232909905995)) (lf 3440927)) (node (node (lf 51129237069837) (lf 6346391615862070296604) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 7748371176069194350600) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 134148204118066) (lf 761937) (lf 761937)) (lf 3318163)) (node (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 7748515293456293724172) (lf 51132458639373) (lf 51132458639373)) (lf 1675407239156768820) (lf 783715955561054232)))) (node (node (node (node (lf 1335435) (lf 900809546141335580) (lf 1335435) (lf 1335435)) (node (lf 163831125229612) (lf 9371783754641110941742) (lf 163831125229612) (lf 163831125229612)) (node (lf 1695823) (lf 693632411296284686) (lf 1695823) (lf 1695823)) (lf 69826975031351)) (node (node (lf 7527046286980976582794) (lf 900818892459933748) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987412517) (lf 88520752775190) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 7748515298953851863062) (lf 48934106587159) (lf 48934106587159)) (lf 3260675)) (node (node (lf 118207768879251) (lf 6641530507245635469328) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 115459526344786) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 9076680879959936892964) (lf 6241869901) (lf 6241869901)) (lf 3162419)) (node (node (lf 87421577519247) (lf 7822194192156302082076) (lf 87421577519247) (lf 87421577519247)) (node (lf 178126521466949) (lf 9002893888271801679880) (lf 178126521466949) (lf 178126521466949)) (node (lf 1982626) (lf 1108019656671527022) (lf 1982626) (lf 1982626)) (lf 3408249))) (node (node (node (lf 1122313) (lf 900809546275553310) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 88519813898248) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 747675610851360782) (lf 5436465225) (lf 5436465225)) (lf 16712130805)) (node (node (lf 113811198713999) (lf 1116992774085738550) (lf 113811198713999) (lf 113811198713999)) (node (lf 30239992635415) (lf 88521021702170) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 7453223280784909303834) (lf 14967038103) (lf 14967038103)) (lf 3244303)) (node (node (lf 972865490711134344) (lf 7822230214356251344912) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 6051171642093026263048) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1107976775717503014) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 1351843) (lf 8043618171436002656284) (lf 1351843) (lf 1351843)) (node (lf 1646789) (lf 7231763265011608305676) (lf 1646789) (lf 1646789)) (lf 16913400012) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 918826693899681832) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465350049934) (lf 88519813742600) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027399313) (lf 945833994456023054) (lf 14027399313) (lf 14027399313)) (lf 139654890143930)) (node (node (lf 114908697043081) (lf 981896879892283468) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 91262820859937) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 7453367395972985421850) (lf 14564384969) (lf 14564384969)) (lf 3424537)) (node (node (lf 120409073885339) (lf 8043555118842196099096) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 6125012661583527231496) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 909834881834975282) (lf 14967070879) (lf 14967070879)) (lf 3162451)) (node (node (lf 30239321546759) (lf 8043537107742221467678) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410416455883) (lf 9002749775282748817420) (lf 120410416455883) (lf 120410416455883)) (lf 16577896691) (lf 927831143100301328))) (node (node (node (lf 42333143965709) (lf 1080958479508570156) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 738678859104550926) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113170) (lf 738672809643114518) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 14093889002893308837950)) (node (node (lf 151738242203676) (lf 1117012565295038554) (lf 151738242203676) (lf 151738242203676)) (node (lf 12416524441) (lf 115459526115378) (lf 12416524441) (lf 12416524441)) (node (lf 12765570287955624935450) (lf 7231871364596804927524) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178789)) (node (node (lf 121508719730829) (lf 7526983236581629083676) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548465) (lf 747672308289945608) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 909834884250943556) (lf 1827037) (lf 1827037)) (lf 3473761)) (node (node (lf 31338833158153) (lf 8043699237328807100446) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432139) (lf 909804097925365772) (lf 14027432139) (lf 14027432139)) (lf 139104933028053) (lf 900809545872900120)))) (node (node (node (node (lf 11074084997) (lf 963859940924637212) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9371900848231422787630) (lf 1417261) (lf 1417261)) (node (lf 61029271330831) (lf 6125057700878335901710) (lf 61029271330831) (lf 61029271330831)) (lf 140204444672183)) (node (node (lf 17043571204103) (lf 963869287243235380) (lf 17043571204103) (lf 17043571204103)) (node (lf 7852171301) (lf 88520753266710) (lf 7852171301) (lf 7852171301)) (node (lf 12618104422856315822102) (lf 7748542320551616135190) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3350935)) (node (node (lf 819742003801809042) (lf 8043483056850111528976) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107757) (lf 135247849963553) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9076707901557701165092) (lf 8389369941) (lf 8389369941)) (lf 3326259)) (node (node (lf 8191210140627843104918) (lf 7527055294175667142684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 116561655931012) (lf 9002920909869565952008) (lf 116561655931012) (lf 116561655931012)) (lf 16712081609) (lf 3539321))) (node (node (node (lf 40133852209159) (lf 963859941058854942) (lf 40133852209159) (lf 40133852209159)) (node (lf 3154436111) (lf 725156514947497992) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 78072707956750) (lf 5436448785) (lf 5436448785)) (lf 16712114361)) (node (node (lf 927837190414786698) (lf 954865386523361338) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 93694038668630720082395158) (lf 747687708901818404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 9076536759274302636058) (lf 1777753) (lf 1777753)) (lf 3440913)) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 7453124191697502322696) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 9002893904764476096550) (lf 6376087639) (lf 6376087639)) (lf 3293509)) (node (node (lf 160531650773029) (lf 9371783744745506291740) (lf 160531650773029) (lf 160531650773029)) (node (lf 14564270217) (lf 9076437672385918910476) (lf 14564270217) (lf 14564270217)) (lf 138554572898476) (lf 3539327))) (node (node (node (lf 900803498022609028) (lf 981877088682983464) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719377) (lf 725164211797442572) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 1107963581578461198) (lf 50033618231379) (lf 50033618231379)) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 963883580894396494) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 909818394999078950) (lf 3825639465) (lf 3825639465)) (node (lf 16711885013) (lf 9076680874462378754074) (lf 16711885013) (lf 16711885013)) (lf 3244315)) (node (node (lf 8043492070650799079562) (lf 7822230218754297856024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 7748326140072920563720) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 1107993268392067122) (lf 17114587343) (lf 17114587343)) (lf 3293523)) (node (node (lf 3691372583) (lf 6715425577628246376478) (lf 3691372583) (lf 3691372583)) (node (lf 113263389532298) (lf 747674511339733004) (lf 113263389532298) (lf 113263389532298)) (lf 16577880275) (lf 1080953530431176720))) (node (node (node (lf 1207006484530069517) (lf 837765199141748782) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686377) (lf 88520215904270) (lf 16174686377) (lf 16174686377)) (node (lf 7852433491) (lf 7231871356900223533078) (lf 7852433491) (lf 7852433491)) (lf 1056895)) (node (node (lf 47830836387863) (lf 1135043456478969976) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124059) (lf 17247879218) (lf 4094124059) (lf 4094124059)) (node (lf 121510733373595) (lf 9002758795676143108132) (lf 121510733373595) (lf 121510733373595)) (lf 3326245)) (node (node (lf 990895282853224588) (lf 8043492070646436053020) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515681) (lf 747672312316477448) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 9076743947946906239044) (lf 1826977) (lf 1826977)) (lf 3285391)) (node (node (lf 101716168335525) (lf 8855419026968287068190) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713566560397) (lf 1098955282677874700) (lf 112713566560397) (lf 112713566560397)) (lf 1135043461982863572) (lf 981874339165716504)))) (node (node (node (node (lf 13221798021) (lf 1134996726765027356) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 7822338320538517733428) (lf 3020201997) (lf 3020201997)) (node (lf 14027448463) (lf 7748371179367729233934) (lf 14027448463) (lf 14027448463)) (lf 1144050661371822262)) (node (node (lf 43433863667727) (lf 1135006073083625524) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036562613) (lf 1107974029086474262) (lf 134153036562613) (lf 134153036562613)) (node (lf 16577667287) (lf 945838392502534166) (lf 16577667287) (lf 16577667287)) (lf 3547567)) (node (node (lf 963870386419851410) (lf 7822176171160722800656) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107357) (lf 6124949611188743929864) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1098968476817408036) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 270367) (lf 6862999529118679597084) (lf 270367) (lf 270367)) (node (lf 1753288) (lf 9076743914961557405704) (lf 1753288) (lf 1753288)) (lf 16644964552) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 1134996726899245086) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 738678858701897736) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 7748515294555805351950) (lf 14027448525) (lf 14027448525)) (lf 17114833115)) (node (node (lf 9346855575561) (lf 1144016570873266234) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 909817295487451172) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 9002758790178584969242) (lf 5973401625) (lf 5973401625)) (lf 3178773)) (node (node (lf 50031738740763) (lf 7526974227183351070744) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 9076437670186895654920) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 9002920926362240368678) (lf 8523604055) (lf 8523604055)) (lf 3162443)) (node (node (lf 95119098552453) (lf 8043699236229295472668) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490495625) (lf 7231817308207136849932) (lf 13490495625) (lf 13490495625)) (lf 8523735087) (lf 756694357259911184))) (node (node (node (lf 9597722763) (lf 1144006675268616232) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 909815644810723340) (lf 7583703085) (lf 7583703085)) (node (lf 185823505596499) (lf 7453178242589612261398) (lf 185823505596499) (lf 185823505596499)) (lf 14020102025498824769596)) (node (node (lf 115459056910483) (lf 963886879429279828) (lf 115459056910483) (lf 115459056910483)) (node (lf 8120639513) (lf 91266847391777) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 9076707896060143026202) (lf 16711884953) (lf 16711884953)) (lf 3473693)) (node (node (lf 8043618172539877081226) (lf 8043618169236979400728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466993) (lf 6125057697579801018376) (lf 466993) (lf 466993)) (node (lf 778333) (lf 1107996566926999602) (lf 778333) (lf 778333)) (lf 3359067)) (node (node (lf 100617059377319) (lf 8043591150937750011934) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 945832893065084940) (lf 44535388921925) (lf 44535388921925)) (lf 68727597867061) (lf 734172511369134104))) (node (node (node (lf 112711552835723) (lf 963865988708352046) (lf 112711552835723) (lf 112711552835723)) (node (lf 168229171789875) (lf 945844441963970574) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206597) (lf 9002758787979561713686) (lf 134705007206597) (lf 134705007206597)) (lf 2105599)) (node (node (lf 47830836371463) (lf 5829855753602429288464) (lf 47830836371463) (lf 47830836371463)) (node (lf 11584834534455804051482) (lf 135247849472033) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967070875) (lf 945846087204618276) (lf 14967070875) (lf 14967070875)) (lf 3457321)) (node (node (lf 52228882915351) (lf 9371657643955939688476) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 909801896485994504) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 9002956974950468698186) (lf 1810593) (lf 1810593)) (lf 3482023)) (node (node (lf 101716168335497) (lf 9372062974519473537064) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432133) (lf 6051207674188580175886) (lf 14027432133) (lf 14027432133)) (lf 1135043461982617780) (lf 1144003925751349272))))) (node (node (node (node (node (lf 1204357) (lf 810737553593761820) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 7822230230848925761582) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758931085) (lf 9076473702282449567758) (lf 13758931085) (lf 13758931085)) (lf 8121147479)) (node (node (lf 6346382602072256233604) (lf 1144009973803499566) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538661834789) (lf 725164212468531222) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364932) (lf 82470754467862) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195139)) (node (node (lf 10256777044238889312262) (lf 8043465042451602014224) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094124077) (lf 1107993271278157892) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 7748515306650433257508) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260715)) (node (node (lf 86441664369572614550798358) (lf 6862963500321660567580) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 7453367386077380771848) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 1098993765584846930) (lf 1712289) (lf 1712289)) (lf 3309941))) (node (node (node (lf 1543626759) (lf 810737553727979550) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 9150566947541339553850) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378728590) (lf 7231871352502177021966) (lf 999913480378728590) (lf 999913480378728590)) (lf 113643749955258445950812216)) (node (node (lf 96216999387275) (lf 963870386754863158) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 909815645750247450) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134423) (lf 6125057707475405668378) (lf 14430134423) (lf 14430134423)) (lf 3293453)) (node (node (lf 3825410057) (lf 7527055287578597376016) (lf 3825410057) (lf 3825410057)) (node (lf 12684992669) (lf 9076428662987640897544) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 945847186716246054) (lf 16980353237) (lf 16980353237)) (lf 3473729)) (node (node (lf 1319069) (lf 7379535384781250838556) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039078920) (lf 6051171644292049518604) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16980517037) (lf 3539325))) (node (node (node (lf 9740205152083657170950) (lf 819747502097350696) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 96768768655502) (lf 882794046778015752) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948557) (lf 909805197436993550) (lf 16174948557) (lf 16174948557)) (lf 17114554555)) (node (node (lf 114908697059469) (lf 1135017068199903304) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287310998) (lf 1098968477689872420) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973286937) (lf 84669777723418) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 102815008792731) (lf 8043492068447412797464) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 9002686722688942260232) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 1098969576329035814) (lf 14967070935) (lf 14967070935)) (lf 3391821)) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 181424653697099) (lf 7231862344203410636812) (lf 181424653697099) (lf 181424653697099)) (lf 1974481) (lf 837759150552727568))) (node (node (node (lf 13624369291) (lf 918828892922937388) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 725162012908371982) (lf 11879702697) (lf 11879702697)) (node (lf 133605361344659) (lf 7231862349700968775702) (lf 133605361344659) (lf 133605361344659)) (lf 2072765)) (node (node (lf 151736094523416) (lf 1117010366271782998) (lf 151736094523416) (lf 151736094523416)) (node (lf 12416622761) (lf 107762944606258) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 1107970178648227866) (lf 52232909840411) (lf 52232909840411)) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 6641539521041959993372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 738665113061720072) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 135247849963570) (lf 729169) (lf 729169)) (lf 3375457)) (node (node (lf 26940786663461) (lf 9371783745845017919518) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052440094493458444) (lf 882782500161093644) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1675405039931916340) (lf 810737553325326360)))) (node (node (node (node (lf 1335443) (lf 918823944650850332) (lf 1335443) (lf 1335443)) (node (lf 19998818348) (lf 7822347324439237607470) (lf 19998818348) (lf 19998818348)) (node (lf 44535523139599) (lf 7748326143371455447054) (lf 44535523139599) (lf 44535523139599)) (lf 140204444672243)) (node (node (lf 7527046286980775231620) (lf 918833290969448500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7852171315) (lf 882794047717539862) (lf 7852171315) (lf 7852171315)) (node (lf 52232641470487) (lf 882787997719232534) (lf 52232641470487) (lf 52232641470487)) (lf 3293443)) (node (node (lf 118208171548823) (lf 6862891436130552741904) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 1157559258746617938) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 7748542328248197529636) (lf 8389369947) (lf 8389369947)) (lf 3227955)) (node (node (lf 122606218076303) (lf 8043555121041219354652) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 9076680864566774104072) (lf 117111747322053) (lf 117111747322053)) (lf 974959) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 918823944785068062) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288719399) (lf 88520082333708) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 9002758783581515202574) (lf 7583965263) (lf 7583965263)) (lf 16712130777)) (node (node (lf 113811198828687) (lf 1144014371850010678) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258023) (lf 1098966830100152346) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068439) (lf 7748371185964799000602) (lf 135804653068439) (lf 135804653068439)) (lf 3293455)) (node (node (lf 972878685320454294) (lf 7896017190651223769104) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341815) (lf 6124958618387998687240) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 7453367402570055188518) (lf 16980353181) (lf 16980353181)) (lf 3178821)) (node (node (lf 1368227) (lf 8855274910680699322396) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 7748272099076415275020) (lf 13490495625) (lf 13490495625)) (lf 16913399980) (lf 3441023))) (node (node (node (lf 110512261177481) (lf 927833893154439208) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 1098966828892192776) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 9002956941965119864846) (lf 16174948497) (lf 16174948497)) (lf 139654889947322)) (node (node (lf 7674566190327676371080) (lf 1117004868713644108) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 91270270042150) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 7748515301152875118618) (lf 16711885015) (lf 16711885015)) (lf 3473689)) (node (node (lf 120409073901723) (lf 7527055291976643887128) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 693629112761401352) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 945863679390810162) (lf 14967038159) (lf 14967038159)) (lf 3195219)) (node (node (lf 3691323431) (lf 6862963501421172195358) (lf 3691323431) (lf 3691323431)) (node (lf 113813212455051) (lf 747674507313201164) (lf 113813212455051) (lf 113813212455051)) (lf 2007283) (lf 954852740864573456))) (node (node (node (lf 42334217707533) (lf 1144008874291871788) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 738668412871671822) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 9002749780780306956310) (lf 1744981) (lf 1744981)) (lf 14093889002892771967038)) (node (node (lf 1237015) (lf 1135026963804553306) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 141301337702450) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 7453232293481722200100) (lf 14832853203) (lf 14832853203)) (lf 3227941)) (node (node (lf 990879889489084556) (lf 7600770212876601507868) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548449) (lf 7231871349203642138632) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 9002920942854914785348) (lf 1827033) (lf 1827033)) (lf 3490145)) (node (node (lf 10920724719606218145800) (lf 8043708244528061857822) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912724082829) (lf 945832894944395276) (lf 114912724082829) (lf 114912724082829)) (lf 139104933028021) (lf 927831143637172248)))) (node (node (node (node (lf 13221568645) (lf 981874339434151964) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 7896026217641687826484) (lf 3288703013) (lf 3288703013)) (node (lf 12322848423588720623630) (lf 738668407570071566) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 136905775308983)) (node (node (lf 25840603766799) (lf 981883685752750132) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 141297311399958) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564384979) (lf 909809595483504662) (lf 14564384979) (lf 14564384979)) (lf 3449251)) (node (node (lf 963857191877664914) (lf 6346391609265000529936) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107741) (lf 135248588226670) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 945846089083928612) (lf 8389369933) (lf 8389369933)) (lf 3359031)) (node (node (lf 8191210140627843104910) (lf 7600842270470639566876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 116561924366468) (lf 9076707886164538376200) (lf 116561924366468) (lf 116561924366468)) (lf 16712081577) (lf 3187075))) (node (node (node (lf 40134925950983) (lf 981874339568369694) (lf 40134925950983) (lf 40134925950983)) (node (lf 7449468967) (lf 630578723279699976) (lf 7449468967) (lf 7449468967)) (node (lf 7583965257) (lf 1098956382189010958) (lf 7583965257) (lf 7583965257)) (lf 16711884985)) (node (node (lf 927837191354318991) (lf 963872585778118714) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93696104730989123407757334) (lf 90170758414372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 747682203894595610) (lf 5973401685) (lf 5973401685)) (lf 3457297)) (node (node (lf 32437673631771) (lf 6346382606463792283672) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 7748272096877392019464) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 9076680881059448520742) (lf 6376087631) (lf 6376087631)) (lf 3342661)) (node (node (lf 160532187643941) (lf 8043681221830785957916) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646729) (lf 675616917301673996) (lf 1646729) (lf 1646729)) (lf 69826572574799) (lf 734170311808974864))) (node (node (node (lf 900812294115631236) (lf 1080956280485314600) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583703087) (lf 747686058225090572) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846528083) (lf 9076897040647423164430) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1711438235534524508)) (node (node (lf 10403111059) (lf 1080977171206242382) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 945847186716147745) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 7748542322750639390746) (lf 14564368537) (lf 14564368537)) (lf 3277083)) (node (node (lf 8043618172539944263826) (lf 7896017195049270280216) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9371806279240076607646) (lf 693629116787933192) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14966972575) (lf 945866977925742642) (lf 14966972575) (lf 14966972575)) (lf 3342675)) (node (node (lf 3154436103) (lf 6862999530218191224862) (lf 3154436103) (lf 3154436103)) (node (lf 119860459298954) (lf 9002758782482003574796) (lf 119860459298954) (lf 119860459298954)) (lf 1990867) (lf 1116982327450206224))) (node (node (node (lf 1207006484530167821) (lf 900815593925050414) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686353) (lf 78073983025166) (lf 16174686353) (lf 16174686353)) (node (lf 7852433477) (lf 7453232285785140805654) (lf 7852433477) (lf 7852433477)) (lf 1056893)) (node (node (lf 30238247673863) (lf 1144050655733727352) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228341811) (lf 134148203626529) (lf 4228341811) (lf 4228341811)) (node (lf 14832853147) (lf 9076545771971115532324) (lf 14832853147) (lf 14832853147)) (lf 3211559)) (node (node (lf 1302559) (lf 8855148809891132719132) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 9002758780282980319240) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 1098986069003452484) (lf 1810649) (lf 1810649)) (lf 3375473)) (node (node (lf 92919941079177) (lf 9150566932148176764958) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738507) (lf 1107962482066833420) (lf 14832738507) (lf 14832738507)) (lf 1135043461982863540) (lf 1080953530968047640)))) (node (node (node (node (lf 882795696314450053) (lf 1144003926019784732) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 4094009357) (lf 9150539922645040398388) (lf 4094009357) (lf 4094009357)) (node (lf 14966972619) (lf 738668411596603406) (lf 14966972619) (lf 14966972619)) (lf 1117028513516011702)) (node (node (lf 9961448981879765196806) (lf 1144013272338382900) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134152768102564) (lf 1107967980363235350) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384919) (lf 9002956946363166375958) (lf 14564384919) (lf 14564384919)) (lf 3178761)) (node (node (lf 1253401) (lf 6420241635954756255760) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 630578717978099720) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 1107975676206366756) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 270365) (lf 7379508363183486566428) (lf 270365) (lf 270365)) (node (lf 1753294) (lf 1098953083654619144) (lf 1753294) (lf 1753294)) (lf 16644964520) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 1144003926154002462) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 747672307484598280) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 882783599672721422) (lf 14027448521) (lf 14027448521)) (lf 17114833083)) (node (node (lf 82209907429036952849072140) (lf 918844286085726280) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322663) (lf 90170758905892) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 9076545766473557393434) (lf 5973385289) (lf 5973385289)) (lf 3277077)) (node (node (lf 1270046982769180699) (lf 8043483061248158040088) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341871) (lf 6051207670890045292552) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 9076707902657212792870) (lf 6376054815) (lf 6376054815)) (lf 3244363)) (node (node (lf 810742502202319010) (lf 8043708243428550230044) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14027399305) (lf 7748326142271943819276) (lf 14027399305) (lf 14027399305)) (lf 7449731119) (lf 774708755769425936))) (node (node (node (lf 10403029131) (lf 783720904101576748) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 945844441829752844) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 693636813369327638) (lf 120410953392339) (lf 120410953392339)) (lf 2072821)) (node (node (lf 3557007385) (lf 981901277938794580) (lf 3557007385) (lf 3557007385)) (node (lf 12416639157) (lf 91270270533670) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 945840591525789722) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 1286173) (lf 7822338305145354944536) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 738665109035188232) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 115456103563314) (lf 778329) (lf 778329)) (lf 3391835)) (node (node (lf 95668787273890) (lf 8043600158137004769310) (lf 95668787273890) (lf 95668787273890)) (node (lf 51132458688581) (lf 76973196328972) (lf 51132458688581) (lf 51132458688581)) (lf 66528305913909) (lf 734173610880778264))) (node (node (node (lf 95118293082253) (lf 981880387217866798) (lf 95118293082253) (lf 95118293082253)) (node (lf 168229171806259) (lf 88520216395790) (lf 168229171806259) (lf 168229171806259)) (node (lf 9003002018649834406084) (lf 9076545764274534137878) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105597)) (node (node (lf 47832447049751) (lf 6346364587667236257808) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107355) (lf 909834887673495620) (lf 12685107355) (lf 12685107355)) (node (lf 14698569931) (lf 90167335862308) (lf 14698569931) (lf 14698569931)) (lf 3506473)) (node (node (lf 34636696870927) (lf 6862945485923151052828) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 945830694041829384) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 9076743951245441122378) (lf 1777873) (lf 1777873)) (lf 3506545)) (node (node (lf 12416524455) (lf 7527055302971760164908) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 6124994650483552600078) (lf 114912724033677) (lf 114912724033677)) (lf 2023543) (lf 734173611149213724))))) (node (node (node (node (node (lf 1335429) (lf 819744752848519196) (lf 1335429) (lf 1335429)) (node (lf 3959808045) (lf 7600896323561772761134) (lf 3959808045) (lf 3959808045)) (node (lf 14832738445) (lf 6051225688587089690638) (lf 14832738445) (lf 14832738445)) (lf 8121147447)) (node (node (lf 7526974222789667537028) (lf 819754099167117364) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094074931) (lf 738678859641421846) (lf 4094074931) (lf 4094074931)) (node (lf 1098999269854716100) (lf 1107967979624480790) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3227907)) (node (node (lf 10256777044239291965446) (lf 5829873768000938803216) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124061) (lf 945866983227408458) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 882795694300626980) (lf 1810525) (lf 1810525)) (lf 3309867)) (node (node (lf 86441664369572614550798350) (lf 7527046286976412385308) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 7748515291257270468616) (lf 178125984563269) (lf 178125984563269)) (node (lf 9445732885817342951584) (lf 1108000964973805650) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342709))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 9298140900131284402234) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 7453232281387094294542) (lf 1712209) (lf 1712209)) (lf 13872528070710259286072)) (node (node (lf 113809185431691) (lf 981884785264377910) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772698647) (lf 945844442769276954) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 738675004639838234) (lf 135804116164759) (lf 135804116164759)) (lf 3326221)) (node (node (lf 5972893705) (lf 7822203192758487072784) (lf 5972893705) (lf 5972893705)) (node (lf 16980091053) (lf 5534662808028219293704) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 91266847490086) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 1319065) (lf 7527109337371195686940) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 6124958620587021942796) (lf 14027399365) (lf 14027399365)) (lf 16174915757) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 837761900606865448) (lf 110510650499205) (lf 110510650499205)) (node (lf 104465417232526) (lf 909815644542287880) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027432081) (lf 9002920913168100835342) (lf 14027432081) (lf 14027432081)) (lf 16309248187)) (node (node (lf 114908697059465) (lf 1144024267454660680) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986675685179542) (lf 1107975676205760545) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901657) (lf 1098962979258777626) (lf 8120901657) (lf 8120901657)) (lf 3375385)) (node (node (lf 120407194837147) (lf 6641602569237720039448) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 9076473698983914684424) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 1107976775717994534) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 181425459003467) (lf 7453223273088327909388) (lf 181425459003467) (lf 181425459003467)) (lf 1974449) (lf 900809545336029200))) (node (node (node (lf 1155085) (lf 927836092177694764) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 725164211931660302) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639890) (lf 7453223278585886048278) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16980549853)) (node (node (lf 151738242007064) (lf 1135024764781297750) (lf 151738242007064) (lf 151738242007064)) (node (lf 12416622745) (lf 141300398063666) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 9076897047244492931098) (lf 50033349713947) (lf 50033349713947)) (lf 3490079)) (node (node (lf 121506572230797) (lf 6862900449926877265948) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105535) (lf 9002749773083725561864) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 1108019656671526962) (lf 1056849) (lf 1056849)) (lf 3408225)) (node (node (lf 31338833174565) (lf 8043681222930297585694) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249052440094493409292) (lf 9002893890470824935436) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1675407238955171892) (lf 819744752580083736)))) (node (node (node (node (lf 89070240874628) (lf 927831143905607708) (lf 89070240874628) (lf 89070240874628)) (node (lf 19998916652) (lf 8043735274921919152174) (lf 19998916652) (lf 19998916652)) (node (lf 52232104534031) (lf 693632415322816526) (lf 52232104534031) (lf 52232104534031)) (lf 136905775538391)) (node (node (lf 7527046286980976582788) (lf 927840490224205876) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825639461) (lf 909815645481811990) (lf 3825639461) (lf 3825639461)) (node (lf 65426781003799) (lf 9002893895968383074326) (lf 65426781003799) (lf 65426781003799)) (lf 3318163)) (node (node (lf 118209782161559) (lf 7600761199080276983824) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 1108000967859552338) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 909817292064899108) (lf 6241869853) (lf 6241869853)) (lf 3277107)) (node (node (lf 122606218043535) (lf 9297933718055750565916) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924391109) (lf 7748542312855034740744) (lf 116561924391109) (lf 116561924391109)) (lf 909351) (lf 3449251))) (node (node (node (lf 22541129293831) (lf 927831144039825438) (lf 22541129293831) (lf 22541129293831)) (node (lf 3288719375) (lf 88520216551438) (lf 3288719375) (lf 3288719375)) (node (lf 5436465169) (lf 9076545759876487626766) (lf 5436465169) (lf 5436465169)) (lf 16712130745)) (node (node (lf 783713206245908618) (lf 918836589504331834) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633258007) (lf 1157559254988521498) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577650839) (lf 738675008666370074) (lf 16577650839) (lf 16577650839)) (lf 3375377)) (node (node (lf 7969822190145161576584) (lf 7600977371862391160848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 639585917232857096) (lf 4228341807) (lf 4228341807)) (node (lf 9298154428528259072156) (lf 7748515307749944885286) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3227973)) (node (node (lf 1351717) (lf 9150422815860589019164) (lf 1351717) (lf 1351717)) (node (lf 1712329) (lf 639588120282644492) (lf 1712329) (lf 1712329)) (lf 16107798700) (lf 3473791))) (node (node (node (lf 110512261243017) (lf 954855490918711336) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719405) (lf 725157614727577612) (lf 3288719405) (lf 3288719405)) (node (lf 8855378520966094717072) (lf 9076743918260092289038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 138554707230906)) (node (node (lf 7674638256168252850316) (lf 1135019267223158860) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 91268122558502) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 882790196742488090) (lf 14564384921) (lf 14564384921)) (lf 3490073)) (node (node (lf 120409073868947) (lf 6715425574329711493144) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819226783) (lf 7231817306008113594376) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 107759522054194) (lf 17114587351) (lf 17114587351)) (lf 3227987)) (node (node (lf 2751782919) (lf 7527046288075924013086) (lf 2751782919) (lf 2751782919)) (node (lf 120410282221707) (lf 7453232280287582666764) (lf 120410282221707) (lf 120410282221707)) (lf 16443662547) (lf 963859940119330832))) (node (node (node (lf 42334217805837) (lf 810743601377476654) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 747686058359308302) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 9076536757075279380502) (lf 64327135158341) (lf 64327135158341)) (lf 115457138711701987074490430)) (node (node (lf 17044108140551) (lf 1144034163059310682) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622809) (lf 7382384673) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 7748380198661611896868) (lf 121510733439131) (lf 121510733439131)) (lf 3260709)) (node (node (lf 990895282853224602) (lf 7822131141761518780444) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105533) (lf 7453232278088559411208) (lf 2105533) (lf 2105533)) (node (lf 1827025) (lf 9076707919149887209540) (lf 1827025) (lf 1827025)) (lf 3514795)) (node (node (lf 10920724719606218129416) (lf 8043735266125826129950) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 121509793849541) (lf 9002956940865608237068) (lf 121509793849541) (lf 121509793849541)) (lf 136905641074869) (lf 954852741401444376)))) (node (node (node (node (lf 11074117765) (lf 1080953531236483100) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 7822257255745224917044) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 7231862345302922264590) (lf 14027448523) (lf 14027448523)) (lf 140204310192311)) (node (node (lf 43432789811215) (lf 1080962877555081268) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 1098966829831716886) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804250415315) (lf 9002920917566147346454) (lf 135804250415315) (lf 135804250415315)) (lf 3482023)) (node (node (lf 963870386017198226) (lf 7526983229984559317008) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107381) (lf 141303753916526) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 9002956954059747770404) (lf 6241755165) (lf 6241755165)) (lf 3424567)) (node (node (lf 8191210140627843072142) (lf 7822203199355556839452) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14430101705) (lf 945830695921139720) (lf 14430101705) (lf 14430101705)) (lf 16174882985) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 1080953531370700830) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243471) (lf 725157614459142152) (lf 4228243471) (lf 4228243471)) (node (lf 5436416017) (lf 1107963581577969678) (lf 5436416017) (lf 5436416017)) (lf 9445854497302812229816)) (node (node (lf 927837191354310794) (lf 1080966176089964602) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101717107859607) (lf 882795697723179044) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 7453232287984164061210) (lf 5973401673) (lf 5973401673)) (lf 3490065)) (node (node (lf 50029859676187) (lf 6641530511643681980440) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 639585921259388936) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 7748542329347709157414) (lf 8523604059) (lf 8523604059)) (lf 3424585)) (node (node (lf 160532187676709) (lf 7600977378459460927516) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027399365) (lf 6125012663782550487052) (lf 14027399365) (lf 14027399365)) (lf 69826572574767) (lf 734172510832263184))) (node (node (node (lf 900812294652502148) (lf 1116985077504344104) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288703017) (lf 88520081686540) (lf 3288703017) (lf 3288703017)) (node (lf 185823237144659) (lf 6051225692985136201750) (lf 185823237144659) (lf 185823237144659)) (lf 1711438235534524476)) (node (node (lf 14161207443) (lf 1135020366734786638) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 945847192018108454) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 909811794506760218) (lf 16711885001) (lf 16711885001)) (lf 3326235)) (node (node (lf 8043618172539944263818) (lf 8043591147639215128600) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 499769) (lf 9002704737087451774984) (lf 499769) (lf 499769)) (node (lf 17114587295) (lf 111058056986674) (lf 17114587295) (lf 17114587295)) (lf 3359063)) (node (node (lf 3691307015) (lf 7822230222052832739358) (lf 3691307015) (lf 3691307015)) (node (lf 119860593516682) (lf 9076545758776975998988) (lf 119860593516682) (lf 119860593516682)) (lf 2007157) (lf 1134996725959720976))) (node (node (node (lf 95117487743115) (lf 927837191689322542) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 882794047180668942) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206611) (lf 7748380190965030502422) (lf 134705007206611) (lf 134705007206611)) (lf 1056889)) (node (node (lf 47832447000599) (lf 1144052854756982908) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341787) (lf 134151224066098) (lf 4228341787) (lf 4228341787)) (node (lf 14967070931) (lf 882795691481907236) (lf 14967070931) (lf 14967070931)) (lf 3309863)) (node (node (lf 17044242358287) (lf 9150296715071022415900) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 9076545756577952743432) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 9076897070334237114436) (lf 1810641) (lf 1810641)) (lf 3441009)) (node (node (lf 11342766245) (lf 9298140884738121613342) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 9076897039547911536652) (lf 121509793849485) (lf 121509793849485)) (lf 1117027414004367540) (lf 1116982327987077144)))) (node (node (node (node (lf 1006706695) (lf 756694358199435294) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 7822347328837284118582) (lf 11879686309) (lf 11879686309)) (node (lf 13893197967) (lf 9002749776382260445198) (lf 13893197967) (lf 13893197967)) (lf 1144050661371592886)) (node (node (lf 9961593097067841052678) (lf 837769597188259894) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 134153036538020) (lf 747686059164614682) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804250415255) (lf 9076743922658138800150) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 1677910025) (lf 7527046280379342618640) (lf 1677910025) (lf 1677910025)) (node (lf 12685058221) (lf 7231754255613330292744) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 9076897052742051069988) (lf 16980353243) (lf 16980353243)) (lf 3375425)) (node (node (lf 270361) (lf 7822230220953321111580) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 1107960283043577864) (lf 1646665) (lf 1646665)) (lf 16107765928) (lf 3441021))) (node (node (node (lf 9740061028098951421958) (lf 774711505823563816) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 105015105872015) (lf 747686057956655112) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 9002893891570336563214) (lf 16174948559) (lf 16174948559)) (lf 16980533467)) (node (node (lf 82209907429036952849072136) (lf 954873083104755784) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 141298250924068) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 882790193923768346) (lf 8120901717) (lf 8120901717)) (lf 3293461)) (node (node (lf 1270064574955225115) (lf 6641539518842936737816) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341855) (lf 6124994647185017716744) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 945847188595556390) (lf 8523604047) (lf 8523604047)) (lf 3260747)) (node (node (lf 774711505958748292) (lf 8043735265026314502172) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 693631315811188748) (lf 1663051) (lf 1663051)) (lf 69826438094895) (lf 783715955024183312))) (node (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 1157540562351046668) (lf 7583703081) (lf 7583703081)) (node (lf 120410819158163) (lf 9002704744784033169430) (lf 120410819158163) (lf 120410819158163)) (lf 16980549853)) (node (node (lf 5704491033) (lf 1117009266760155220) (lf 5704491033) (lf 5704491033)) (node (lf 12416639145) (lf 141298385141798) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278171) (lf 9002956948562189631514) (lf 51133398278171) (lf 51133398278171)) (lf 3359007)) (node (node (lf 1946378253) (lf 8043735262827291246616) (lf 1946378253) (lf 1946378253)) (node (lf 1564861) (lf 7231862342004387381256) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 1098993765584617522) (lf 778321) (lf 778321)) (lf 3440987)) (node (node (lf 100066833784994) (lf 7822257243650597011486) (lf 100066833784994) (lf 100066833784994)) (node (lf 42336231399437) (lf 1098955282677383180) (lf 42336231399437) (lf 42336231399437)) (lf 68727329169461) (lf 756694357796782104))) (node (node (node (lf 112710479126669) (lf 1080959579020197934) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 1098966829294845966) (lf 1482805) (lf 1482805)) (node (lf 990910679573217476) (lf 882787994900512790) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105593)) (node (node (lf 47832446984199) (lf 6641512492847125954576) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819325083) (lf 945863684692525124) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 1098968476816916516) (lf 120410684874907) (lf 120410684874907)) (lf 3522857)) (node (node (lf 52228882915343) (lf 7822176177757792567324) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 74774173073416) (lf 1613893) (lf 1613893)) (node (lf 2105561) (lf 1098989367538335818) (lf 2105561) (lf 2105561)) (lf 3539313)) (node (node (lf 11342766217) (lf 7822230229749414133804) (lf 11342766217) (lf 11342766217)) (node (lf 14027432077) (lf 7748308128972945932302) (lf 14027432077) (lf 14027432077)) (lf 8523817079) (lf 756694358065217564))))))
set_option maxRecDepth 524288 in
private def p25663 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d263bd87488e8f1dec3a347598f1e1d6239bc78f0e6d1c5e3c787168ebb1e743ae47458f3a1d1238dc79d0e351d6e3d4875a8ed71dcc3c146d58ee61b5235ec7730d791a8e3c486a28d3f1e5c34f47698f2a1e022b4c7710ad11d9e3b585688ecb1da42b447278ece15a2392c7650ad10d76393835c8d071c941ae40018d060002348c69100011a1634280008307066c0c14185833606120c3c19b030d06060cd8180817f068405f41898336062221ac4351c4139be2a88e6e9ceb19ec73a4e6d835239b272bc0191cad39760d38e5c9ce7006c1c94e5f861e397a71dc1a11c7538b633c8e2c9c1b0b947064e038886380a069c1a901a503360d480cc81a306a406840cf8352033a0b6c1a502d905c60d28170832f068c0cb41938346064a098c1a7026104ae0d3812a825b069c09641dd835a07720efc1ad03bd19c633d86708c6f19fc31b41bf835606fa0dec1ab0379070e0d581c28323068c0c8419583460652732c1a91ce537d60d38e64829314840a4472383da0d7439186f98f1e1be2382c27d0e0a083a394c35d0ad237d43944e8588da115a38fc71f06b91cae1ae872b0e511c3e13e82110e0b1c143874e83831602c270ec0d50316387273cc0c3015d092e0308e78848b09141b1824a9d030a8c13e468b8d16000273fcaf3055a2c5a73ec0bb01411ab63b186ac952b2b7c57982ab152939ee06a818b023539e60c580b69cef2494497809b122d36a60bb80250d57028c0008da90d55388633c8e209ceb15243384e73889a09d40684e71888614742c345c18cf21702737c1a7021a065a736c44b019d39ae33e82e90bda18da0b9c1a502e539a618a86589ccf1b7c3634e65821e0b8472e4e638996153421e85869cc30e0421883e69cbf19d428985df0cb53976267812c9cb71a0433f8dbe9cb308a420485b29caf0fcc02f80869c8b1df435bc76f0d6d38ee1308439017928a602e8e3a93f3129408a49e5802a39124e4c7a30dbb1dbc36e49b38b96162a1d6c3ad00ad25ee4f289c9136604ec4bd49e593f2279409b8a288dd31ba472ac67d1ca91ba633e867b0af215c428285d50c951a6e34d86e89c871a0433e85ac8eaf1d5c2e149f9827204d44fc41b98372390a72ac67b0c99394e1d583929ca30eb40294e4f845216b271ac0611c691bee3bd86fa9c9b035470246cb8f1e1b2a725c2971c85367e2e98d9e8f271c8c1ae47918d961e3c35947198f260ad434d87188e2b1ea438a46cf8f221dbc3674e49821e04ba715c5db1c551ad62b486cb0f1e1da234bc6970d691b7e3d486de9c8f115c6dd8278838306ac0e04e4587760e42712c38b1c4a06d235cc69b0d71390e33f867d0afe15e42fa85fb0b9e11fa1bdc58306f60de402680d29c831a0433f81f70b3938fe1c38e25036538f633e86810b551de634b877880ef01dc0074e3b81b2003a71cc017001d1bfe34d86fe9c6f06e41504e3581aa003a719c38d090d38c602f800e9c5f01940074e2d84c210e42e14e2b861e196a3c5c78b0f371e743cd4e279c4e0e2a714c67f0d021672713c7350de606da712c6f10e671d8c3994e238baa162a710c25f0b85387e33f86810b353876030815a9c37116c3a8c0010ea21dcc3454e198316054a70bc2111b261d3a48fc3df043602ec48f469d8f2a1a7270ac4a50739384e06c8061001d384614981b69c1f19ec2a985869c1b09ac0dc8204931f38341848305131d38364c28313136105be0d2816e9c17017404446958ad21a543b44e098ad219ac3d3876482930c840d2814902dd1e361ae87230d2b1a543c686269bfb37f42824d8d86e20d846c64e078b9a162a702c05d001d055e268848082ab055c00481549bff151c7008dfe9c070e3429184089c03146c28e83948e431c841ae4dff887a0ea42c34dfd8baa119a6f8cdf106b937ee0d581ad040937e602e80849bef174430c4df58d361dc26f9c1db058127ee339867713f51db634a878c8d331a643b685688cdf0d743378df18e3e1e9e3d487a68d871e5c36141e1835a0782369c7890da537be2e8858a9bdb01ec0074deb863e0a626f4c31f04d60df26f3c2391a4d37961a083008e7b1cf436147058ee61c126f1c3c51b4b3694107412f834e04ba6f0c3c71bbf1cb43a74ddd8b1e2f726edc7890d5537661ec83c68cdf19cc33746d98f3a1b626ebc5c10eaf0d743bc877b0e491d4e3d487568d1f11643a985e70d1e1e12362c7730d8937561bc83670485374e2c1837b06f202040674dd19b560f226e7cdcb04211a1e34380009b9b08cc108470980b636e2349c6930e11372e383868d80021a3c3464dc987921d366d282108d531e5c354473d8f2e1d32396c7890e791c0e39687950e151a2638181b30d121bb2379c6930de5371e37587009b3336843a546d1800236640db414182be050407586d10d771e5435d4dc584f636ec22c4dc38ec61d4a6e0c7730ea136fe1d5859a9b7b116c13e8dbb8ea61d8c3884db98032003a6dbc15f01d536d6156827c9b671c2c375c7950dd536c6145827a8d431e543504daf8ee61c3a6d6c3c71b57000439e8da98f121a1a6d3cda3070d369638387418ec61d026d1c73b1b431e543964d9f8cfe19ec25186189b3b06d46cdc0011b331bac3ca86829b2f016c0074d958e0e08426c9c7890e053646252846a8deb1e5c37a4d8f846a08426c6c1ad0481) (q (ReplayFast.packedGroup 6 0xd9e39c84631b3e0d9a39cc1b90dd306b42c5414f829e3812344c1b90c3d118e0dc867d0cf6192c1788463157e187e0d5858a88c7118c72182130aff1a24107446383c638a21bdc04701a50dbe7168e451c7506e672d836f03c20a8c0dc86810cfa16b410985cd160639045738e2b15710dbe2e8861f06cf163c2c68ae2837306e41bf86810cfa16b42d5867b0afe15e41b7836708c60efc1fc837b0baa11f437483cb083e19346e98301026605cc5038a131422265c50789270a1e3da429b873909d5281e23a847116191ba62ea837b08c606e430f836f06ce1ba4180864700ca0f5a374c57906fe15fc23e8a0b1caa140c50486e9140d2826504846f15da0be45544a0b8d0219ec5098a110b6a2832504caf905f22aba374c6810cf61ba4505437b88c619f434085ab07f238a41bd85ad06f20dbc5048e4104512826538861e86f7018c20f80b306f60e62231c5d108c51ba62da8a0888c70dfc33e86810b56160c2bc84090b5a020c03d8589001e0dbc1b3846301aa0c0437444638cfa1a042d585830af210242d68081010601ec231857f0ae20dd41b382c5096207847b6839a88c7162400785830ae20d9c514846301ae064c1ce80af084906e61bf81b906ea0dbc7254a95840a38a20dcc67d0d0216b41bf81b91c51187e33e86810b5a187c54a85d10b222c5a54acaf3152a17345884a9584262b7c7158e41157d187e15181e115be0a8c33f867b1cfe2a54257861e8cdb150c19f866c9edb1a0433e85ad0b56160c2bc837906ea38a472d83b5081208941024a71847208d45384e4f8d0219f41bc836f0356393a72cc6810cfa160c2bc837906de39627b5c05f07f20f4a7b4c26108721df42e14f67869e0652027c04f05d604c27b2c5d50a0203642344f63873e167a7b0c3491ebf0b841614f5d816e02c413380d29d4708ac7514f5b83ee3c940ef81c105ba3d661a482c49eaf123c75e4f558f361c827a9c20d0042372a7a8c2a303bd3d3e0fb81de9e9b01d435186869e970e6c1d784249e9308ac151870e9e8f035c6424f45868a0c027a1c50101b23c027a0c317060104fe34586d5027d3cfe18f826306f9297e52f8a5d06f92a9e5548aa706f93cf66e5820c9e7711bc2f34eff855a09e21c1c3830e5e1cb41e2840b1dfe0e7279cc4d502593cde21f83989e6b008c3484df19be219b2799c72d078d3cc6244839c9e5f137422c4f21891e3c82796c0171b2d0e0e1c1839f07363bfe2448efe9e5708041da859e9e53115c793c39f09120e6a792c1f703b93c8e21d84249dcf3b9c3a14e819d020782790c2af1d793c7e17c870e9dbb0eec76e4f1b80423b1a70ac0250d2112962528e15073610f478d4f1d80421a1a78dc39b1e020ec427b4f1980423c1e3438efd0e5a3c1a78bc27d011f36bc345408b811e000c04544958baa11a4233849509ed3c5675e8c8c9e270d241234f1185c618da787c3af07310b26157827c858f0b241b082c69b6b0be46da4dd989ba3762786c3ab07213b1e763838a9e171bc4784c7330e820e1c783ce8b07893c161568b4089ef13b427b85869e0700641c84f018baa11aa77fc4570e9e1d2c3968da1078a3a2c1c14de19bc2116a77ecec7070d3bee0fe82b703bd3be6010868a9def377c22c4ef583f20772779c47319a13bc60a981a502ce161a777c47308ad3bb635687069dd718dc2ce4ee99d1e3a4a764c2af1d91369e3a884568d4f369c7344073870e01cc35387349b4f12241ce839b08160e7c6d383c49dcf1a4c1064ee5874e0e62771c3ab07313b860f481b29dbf08e41064edd802a0e4a76dc4891da93b66373835c9daf1db43d64ed587560e6a769c01907260e4426485230b0d3b462cf859b05da3b3e26686369d9b181c2f24e85878a0f64742838e9d97371c1064ec9851609e2763cda100013b1617081149d8708cc1064ec183c6077a75fc01f0d213af608f8021020a1b143454ebb803e1a3275cc68d0e2209e275bc6910e860f1275ac18b015d3ace16f82c49d5f0bf47574eb1851a09e2757c2ff06f918e631c858a9d5b14b4755c32902e53aa60f881dc9d4f1da4385440388060e52752c0bb00e53a8e15181e09d430f2474fc48908160e7274ec4e707320e6c20584890792377c3bd4e9b89ce37843bd4e998e5a0f2274bc0210d193a566e186f09d270a247104e9188e60a347234e8f85463a260f081df0456078c7444e8d89ce1dec17c874f1b7a364c151821104560782745c39f08160e62744c68904193a1e2e6865f0c9d39a6238878e9cc3007c05d86870d4601ca715c28b1c4309e46d9cdb3036d37ce1068de983c608ac0ee4db980ba36e23d4c2f904f6083c13f821303851e7623784568f2f006c1ca478183561e023cac01b03851e3e22b8d9907151e260d58e068f07139c17c83c904fa1c4c3a14781802e39323bdc4e708b51d9e3bc8766875b00541d647738a2239823b8c6751cd11dbe33b8e2a8ec70b946f4476185be37ca314c6770c51189e33b862682cb06740b2466b8ce619aa336c6730cd919a633986688c4b19dc31246578cea195a060c1a1018102f60d080bc8b8719e42e14129833e04a232dc6750cb5195633a86548cb319d432c47398ede1d8238ec76f0e711b9e3b786e68d231c7434847138e3a1c4a36bc71d0dad1b0638e86c08d4f1c7435346bf8ec61afa352c7630d49) (ReplayFast.packedGroup 6 0x7ba4e3cfb5034606944e35029866619aa813c58106e60db42bd80df01ba0a6c2408a16a04b36dc35d8000938b068c0d289c4a0470be4156889e9f6b068c0d281551f6a2aac2e8858f0dd22a7a810c1a3034e001408a501f8b0215ec240501d8c9e19440d686389f6b068c0d281551f69406e4e48164a033017c1fc83d4a02f401c10650158352069c1008050a02700b434650118352069c728500f840206fa806c62b0b35402e20882390ae11e3616d84c70f19402602d8fbea00f08ac0575005834a068c0d389330976131c4b8900112ed275606e89d49fef1adc7fb500383460b642cc89ca9ff716041b981a30f661e9433585fd0c6e175c2f58ffaa00315cc1b28fff8c2219c27fac2d904ba00dc1ae86b71fe9184e2b983650c2619c27fec37706ca090a7fdc65b13ed3fe606f89ee9fef00e421b8ff582be03022ffc5ff0cd53fce2f789be9fe31d947f7c759092127d60d181a513c204dc4d7467f8346069433f4939834606940d38939026e25024e2c9c5026a27d27f6c1350a3227da4f1c1a3034a069c4a2813512791a5633b82db098e1a524d8c6970d051d8e07882d11db2062233fc9b113c50fce1f980190cfe0f543b183909fd707fc0ef80570b420b840964fe99f0a0df27f3c51d1d0d3aae1cc839d073e12247c04e9988e611c4684474f9d321d3a0d9c21b03652b1e2928eaa88f72bec1458ac688f311e423d837c9fcb0fc41ea4fe3873610f41ce4fe1863e0a5a7efc32704c608a27eec5d10ca11a0634082109fb70f5421d83d69fb3173432e864e9e03007c2088dd09c3300140018e18880700642014e458876175458185d51e0239142344fd788e211627eac0111b2d3f4e1d5859e9fa307dc2cf4fcf800a021a7e6c1ad1f97090c0574fc98352069400b80869f8f06940d3894701be260a503c37303460d940d38113140e04527e2c2f104f53f0e258839c9f83123c6de4fbf8352068c0584fbd8352068c7ddc41f01613ee61cf80529f6f164456b4fb5956216345554fb383d238fa6d9c2891b6609ea7d8ca3903d22a1a4fcc1a3034e035c4fc4faf8c5617d27d6c37306da0ddc1b28a5f08e229627d5c1e30b413ea62a1833f030d3e9e18a865a9f4b18ac2d04fa385122a2a7d0c40b01613dde0578a4e83f707ec7bb80589ee311047b84f9f85ca0b740ef4f9d863e0c8c2d840338d7e1ccc34680e900660e227cdc017044a070a514c51b0a8a28a27ccc23f06013e5e030818b1c3a03547cac1510a4205ca7c9c3b5073117a62ce82e90bd20a6a039c3df00e53e4602b80510996112c1be4f8f84c210e42e04f8d869e155c338479185b6131c0948791017d3e2e1ed83dd0ec93e2616d86249f0f155c0cb4f8589a213241cd4f838446087c14f4f8188ae36666cc8388869b0d342a786170ce13dfe031841f07a53df615d81e09ef71b0439a4463823e03920fac1f500263c940e084631ef3077c1a482dd029d3dde17081de9eeb0d4c2ab81949ee707dc17181de9ee3099c05580ce9edf09a42d64c7198e2035465a4f6d87320e7474ac5451d293cfe29581729e2302ec0214f038a460df2778c5530ce13bb604a803e9dcf0bac0894045823e0112769c4fd1e013abe0ff81dc9d2b132c56f4ddf8792377c22d4e898a3a1022741c3ef07520df2740c34b022215440cb4e7f84d60c6414f4e7188ea0e22731c1f70b41396e22c86c10ea939665438a391cab06a40d3801303ea0142727c3d90715392e2a881909c8b1324721c54d06f9390608e82a3022d38f627e83d49c7718547884e2b899211742584e2981ae129c2e984669c3f0cb416687209c1314646ffc79b0cb1378628c806f1bab05944e486589ba70b5c2ed86249b4b136c17781309b3f09d4069412d89b604b258bc12d02622794241848701ae129c2e9851b08d52c46257839c87730ee42d04b0d880a3c0a581c51d0a4611a257cc08d010e09b40684af383fa0ae40ef414f829e3cfa252c14f09492bb60a78ed295cf053c7784495829e125227bc14f09ed2b8e0a78eae95bf053c7384abf829e398a3b1c14f1bfd161e0a7876286fb053c2c3429f829e0df214ec29f06d20a724e3c9c713ed26c609b89b09573370c3c24aaf9d2a1162554c71304f52a562a1833f1c1129c615184891d21288e4dd89eb026a288a500c29b0385274606c850102a5261e5008987026a273a4e6c96313a204e44e64a2988ba1412513c5890c9205343254a138186014a4aec0dd12b928460b28e3b0d2e1b6a507c22b1d012836205872d078919ee1e4840b0cf60e72505c4dd1bc128260308e82940f12bc16149c7944e04d44e3474d89ce116239ccdaf04f11a266d283c68d033bb4051467f80be0fcc1e944638026118a33ec1850d3615a233dc48908b515e63a683c488c707d40df414f829e0e7c70f414f9cb6053a0edc2930369053e71e83d90cfe1a042ce814f08c6076c720867d0af22ae42c18e888af31a0433e85790b07084c2d64579829e08ac10683871b421c02105cd93041515c677383c488c737540a74379835a37ba1bac17701450d9e16281de8373084c106414f829e06e4340867d0b1616ac1fc8e4e829f0de41ba86890e722a5433d867d0372192c32485790ae20d9c282814d1cb61a2472c805d0e72118c34085830022053c2d585ad010202bc2128a7110ee249e44285b510fd))) (q (ReplayFast.packedGroup 6 0x19dc09b81a5035224340cc89390a720a440bf8433134e168c33f85a7131e00dc12e82530cb205e43cf86cb02510a460d2850d0a1619fc2d189a682ff00dc12e817f0ad21ae405f42538352069448681990ac610cc4d385a70b46263c33f872b0f4a19620bec1a3105205f47da8163034606944b389390ca21754813417d8ae60d9450c417b82c63ed40bd8137034604e44f081a7128205f406f89df0bde27520becfb502c605ec09c81a3026e2784414858106e637bc31b417b82c63ed40d481a505ee3f64129817b060e24e4486817d052210e421b89ad0b262692148c1a9034a24344be803704ba0d6405f417d83520694486897d006e097416c81a312ce0dcc0cc836d02ee05f41d189ad0cf238b43ab877f0dfe07bc0d782910542266a1d1c1a9034e164c02c8a3906b712bc1cd435983520694486897d006e09740d189670a7216040cc857b034e1acc35b86b90e6e1df42e189ad0b2601644d28a2b098a0e942b4837f0a12121c4d4430786e6058c7ec82530bfa3ed40d481a3034a0db40d3813b120e24cc183896105b2097401b835b12ea164c02c8969149a0d6437e81ef035e0a4c150896486b306940d481a3120e10dc0d38933098a0d621adc1a3034e06947da8163027624cc0d48907006e097416c81990cf210e471687750efa1dfc3d386b70dfe02fc06081ef03da009c34586870d7a1a8c1ad9005205225ea1adc6990a1614246db81b100e905ee7da816305ee05ec2cc835b0352068c0cc81a5127224344b389ad134a14e433c8261087238b426280390efa1adc38e8699017e0e94285850901263b1a1adc1631f6a06a40d181a5034e04ec483893312ea25a421c8e2d098a00e43be83598e3a0e8a183c1631f6a068c0d285370a6625ec800897085ef068c0d289f5027625da129c58106e613020bdc1a502f616544d7417b82c63ed40d181a5027616544bb41639f6a06a40d281631356244c0bd825d04c226044e182f702c605ec7da81a5135606a4489826113860c1c12e898104a626641ad81a312e6069c49e8365098e0d6409480ed01e21d844d1435982c605ec4f989c7034a06a44898259131a3ed44d582611386169c4dd851506b237fc364417f82ee05fc35a8128860f06940d4891304ba26040d3893d0072165c4da417b834606940b1817b012225cc0d48913012a2664179c37706ca091a0bdc1a502c626ac7da82f3034e06940b1893d082a06a4489817b006e260401c89b50b32271416d86771356068c4b98331102a06641ae86e70c7206940b189ab034625cc19881a7127a3ed41b9819906ca25ec7ee854303121d8c076841282f716041b9817b060e2714260cfd90c6d0c1e0d281a902c6244c18381a312e6069c49e837306ca1e4407680f108270b144d1417b834a06a40b18913060e02fc35787a70d6e26ac0d189730662069c49e8fb50bfa104c4e2879101e203cc0bd89a3138219ac30b897a882710540d281631356068c4b98331102a0664260851306ba0c0c4d084130c1a162a289c1a502c620547da81a30ce618e44bd44c1834e06940b1893d05a20b544d189a10c26104a20ac64d034a068c0b189730352244c1b28415137a130404a89991de23ff42e8901c8983058c0d28415137a271c26081a30ab626ac1848675060e25cc19881a7127a06a448981990ec6268c30989c505b61a0c1ae86970dce02fc0c4803901e626d41cb89c0882b06940b189c70982144c4df81a31f6a1454511855b13560c2433a830712e60cc40d3893d0352244c0cc80970ec6268c30989c505b61a0c34b8749017e02f401c8067136a380c1df84148983271c0d2816313560c2433a8307034625cc19881a7127a3ed42c08373033219643cc87a30f4a1e9c39582d105b60b544d189c51342184c4bd85430cd61a642fe84c11fe618da183c1a502c626ac0d189730662069c49e81a912263ed40cc85670ac610cc21c8a231386169c2d189c7131e19643d2872b05b20b6c4c082f78b2a27120b1cfb512b60c1c2b082f702c515860d481a31f6a256c09a8919034a19e433a89c313ee168c2d289eb011601ac51643078352068c7da895b026a24642b981a506ca096413089cd13861694183855d8ce2174432743078352068c7da895b026a246413089c3034a09644e685a50c99058e0d18fb512b604d418389e3033206940b1855d0ac212ec26084c7098a27c44f789c513ce4004801897b0e563fea0b1c1a31f6a256c09a89e302c60b4416d82d513ba27144ed86130c9a104e2c08fdd1cd5058e0d481a31f6a256c09a8919060e278c0cc81a50d061c841ae87791fee38247fa816308261ca47f685171446168c3ab89c288273ed44ad81350346272c4f384130b82165c4e1441383463ed44ad8135106a15cc0d28365082627b41cb89f10a7625ec33885d10c72193a0b1c19912b60c1c3908e090e561e9434186970352068c7da8135123206940b180bd0ab601a403589cd144616a432c89c69c1306a40d18fb512b604d448c8307034a10cc21c8a231386168c70489c692b73f644ad41638d061ca434b8163017928666f7867092b7069c4ad8a2501ba2862512c37306da0a6a3abc26108721d5a4f9c1a50352244c4d58fb504b209844c685a51385195628686548ecf10e43b38e2c9387068c0d289c3026a27ca4e2cfb5138a289237dc6830df6) (q (ReplayFast.packedGroup 6 0x40b62c78d5c8847108c20d837ca057140c80c5029873e3a72813cf33142927364e6838aa03b0a3407a500589ce401280ac4e70d2240163aa87431d421dea3a7c4e70e9e3f5a07ac0e901ea09e2801c15d01d540062388f469ffb140c1ea4ffb88de3d227fbc58f19d93fd62c78cd69fe700947f6c4711e91288e3468a229fbb16346b349ab80121aba1f6c9ab09f213c41f64fdb804a08e479e4fbd8b1e33127ddc58f19d13ed6691858f1aad3e9e0a18f8981fa09f27c3c6d502853dee74e8021076a2dd27b6c3b51d3925de734838b0e6a1b0438989769ed30be46c749ab87ae26ac1ea4f5186920902357c4130d5d3d263488f478eaa1cd44e04f3388e2270a797c0e901ee115a77fc58f195d3bc62c68cb29dcf0ec424d839a8767126c1d946af9efe107c3574eb388e61162753c4751d8d38ee64080d51981316671d80d901ae3162741ce8301b2035c62b4e83995a03546344e4f851a2642721cc6501aa32a2367c3a50ca1058e0b186cf02511d36237874c93bb27746db4db384360be46d94e3f84361b4271dcc8301aa330a71bc6eb060d1c8e12887229c5b086c708475b8eb61962715c6bb0e15387e26e83d49c133b1c34883d90eaa3cbc1ea4df39be606ca701c1ed0dfe1dfa3adc7990eb613aa6f0c7350d471a8c7eb409f8d52027a6cfc2f9132130d617c828d04f52c5e346890c95cf1a3450a4ab9851206da554c50307ad2a563838711145b283c1084a238e0e3b0a50cc2f915512856144890c9427030c04249f785f2083a4fac2f903fe27ce0ef8f4903b927c666280d5190927be63580d5195d27b67a38d5c93d7014c028839f03c638fa4f3c28d01d1278e01880e893c311c41c4412b899e04aa4efc4e70d2927767bd838a93b7099c14f49d5805227524ecc2350419275611a8f3c93a7194c32449cd9e661cba4e5c40706f906d66d8870b0e1a1bac6c981b51bd208424e3cf0b036d27160db86f113871ccc6e189c19e520e224dec9a9185d0fb602f83ed06fa105c1e949bb891212124dac5910b1e314a4d7c0cb084926b6616846f185126ae20e83ec9353163461549a7800a26961da8056934706940d4808493430c5c14c49999b76115a0a4c149011903fe17c87130d2203fc13e4991811e09ea1b3c36306e207e41b3498f877a01524c6c3510c350fde1a0829e87db0fb41fb498583c23acc0ee498183fe077a1d9c3b3073525f618d816e92f70f5c7ed8e4292f30adc77381de92ef09e407b80e892eb15dc2be8486929f28544e980f3129d25564ba89d901e225524bac0fd01ee24fa4b8c12b12a525a614982891869259e1d8839a8e7331442c68c548ddf06d439c86ee8443089c110829e92cb1cd43cfc6f30e261e7a4b0c4e712b73a7422c839f1b312506145879e92733a9c2f3493389ce0be46e2491389ce0f1a486c6f10e221e7e0da81e31ea209e23c8c1ff00ad1a8e351838a8f1b30b43bec58f18a11dd608f80e68ee31d446094767851630ca3b1c3b10ec312741cd47578de206d23a8c58f18391d2628d852307a91cde30285e48e3b0a2c77f4485876a0e6a241c4850aea120a37ec76b0ddd1b2617c808f1b611ae617c8db08d6f1c4426e87331c9e0f521fbc3f706f91ad655c85e48d47137435146b387a61abe7b683d68d470f641ea46958ea21162341c19f0ec519fe0d087568c27067c3c6460d89aa2c5a2ffc19b1529170602e8ae684a70cb4129417b859e05ea2b4c0132029159e0cf869487e7017c1f945638606387a17bc3a71d05095621d82f682ff09540bf4561862637822aec0111425058e26381628a7314647d34513898e3e2226fc0631f7513062a28e2a882b14643b8441380c63ef21d2c3531f0d07d672a81f48747133471d4359889a367a096c2ef0259013e26c804e86130a540de4307851206d217bc43d07210b661b1837105810a8615f81e08523005c11281be84a70c0c166868282ff16e42e0417d86e20dac14b417b867a12ec07b860b038e05e609482b50e2a1b1a0b1c2db0c4d02fe2b981a3034a0d947da817912f615740d181a51f6a05e44bd8163017e04ec09c87fd0c7105e60bd8fb502c602fc09c81a3034e069409d893305b6131c0d489070cee066429b833302f225e428683090cb21e8c3d286990e5610cc21c825912d625d42d389cc82f302fc199816302f63ed409c81a3034e069409d893305b606a44838677033205e4285896b0b4616a44ba89cd060a1d5a0bccfb502c602fc09c813b02f20ccc29b817b0346069c0d28933098e19dc0cc87250f4e17fa0bcc1a50352068c4838433087225ac2d18974817f3f640d281631f6a05f409b893902fe142c28484df1352094c7da816302fa04dc0d281a9121a05e44d680bf01220254179899084a706944d388090352243401c802d134a3bf42c5838d0baa2bfa05fc1a9034a243421c8261017e1adc7b4417f835206940b18fb502fa04dc4868179135a14e40bd8939098e19dc0cc876682f306940b18fb502fa04dc29c817b1272131c33b8199052205e44be82530ad21a6435c87a305b226140bf82a1134d0b6614881a506e60db42d2867f0ede38dc4cd417f83520694486825900da030401c817e85430a440d285a70b46263c32c867e84a7058c7da817d026e06940bc897d0352243421b817f8b2e26920bccfb502c605ec49c82db098e) (ReplayFast.packedGroup 6 0x27ce50c8045213627cc751410b800a042c7f549ff9f8e27fa0e8c1d11a312866022909b000a41a42c68d19000a41923c1c58d1a7d07462c68d1481eb164450c404581ea011484d81d10556164485781d120de32e468f41d18396164484381d11a2628844d590411841074617c847109ce1e0c4ef8fd703a2385a558c3530ce128662c78d1c93df3a741da8b76820f123c157868b1c361b146d7810702760b220b0c5cd1b1503d6022909b01ea0582351c2af091e391a07ac6a308e227bc14490010d821c4c07a869093df33d4157848f1d2232e467946a38d46409c157848f1d2203b40028cb91fd63d5c5b346a3a04e11c407680051fd62da408f8cb91a3e0a348564161808a426c0b089ef1562286467886a305f21c1c10889ab208d2ac64f781610d4628b2085c1ff02161212351c47100121ccc6e186a282c327bc0b08a19001a33b46cc8e0719e505868138e8d05f2058465c8d1093df2ac481389ef0b1a421a65cc00d1c0d250623789411e8d2d66324864f068e0c02381c7031d611ea632e85f88e9f392c0c8841d073901163a790710e9e011484d84710f520abc2478e9108ae1d540068e1520fa26ac2c585cd18591ea607689ab144238547ad8c2e8e9f1d3c2c88045213600144d58a210d261c4c3d4906116b2035485a474f808a00143a789ab14421a4c38987a9210a418484080d5210528862388009143f1d546f0474fa0fa01163a790710e9e3e6484d80451a7a0abc2478e910f1234ea082c021023e0412022c4711f32426c3a780ed058e32e4157848f143e115c20587550e2609e413f8f9b144201141ef9061163532e6022906116ed2ac665c8e9e944311c41e2873b0e7e36846e08f290709287e238837f07320e741cf8489099612c422b856b0a8a1d2c23f8da1143e28841e083848e9f3e6484d8eab2002415c205874f156216442c790611e6a2e7a558cab11973163465c4ab1800a36f45584e9f997a36f606a8c7c8f07139c17c87831d3e36f2830d061090a0804085c10b134d3e6684d8f5b01aa00147bc8f2520fe15ec1b685731f3242e628280be9eb700147ad50b783ee06fa608c2c51e9d2d665ac8ebf182142d65a38ebf180942ce2e585f6a1630aac857c28904f21c4c800497181da00ac08f8970a15b03a43609000a15700847f650739c5603a2022c471000a047c0228ef903c61af483981c0808b008477c80011b821a7422b8f2700892e9e2c78ba6a07740f46774ef796e2163c5cb491389ce3bdc48950398e263d1a7d3c02920713c76014903a945b1c443838a2c8da7008478e868b1c361b4c6d78fa6a15311bc7a350a7882e10741be83f509e60f52852c3df07053a863488e1b0e863a824e0c46f1381428e32985b094330a2450c47538ea6124a0e5c28920021bcc389830704f2072c3484a1994324002814c1d304f936668148d98a143149c23f509f803e3fb26ccc46f1b321d3284ec0d50231426e0068dee9623107c58850999a4e41046195093a1263572831cd570b1a356a82bd0570b1e16446c05057a0ae34e282fc5910b1e361a82cd0631a7d3d9e2c78d7899cb416482f8ce49d473a8c2c68f67193d425e2c68d2aa11b27c42c6908ca12b163c69250938b1a35822fbc62b0bee17d4292847e997331e406a8cb8a123163c69b508b804a05dc845868a9f0f00940bb8f870d15423e2f98323052d423666480d5190d422e3628106a113163461050879966035463742a18542036a842cc0901aa2ff2841cebf169542065fe8ebf167d41fe7bc82f385e63c9283ec0051ef23c941b283770826091a4ccc48f13320b224bbc47112ed41ee2e585f6a0f316346895077883e3aaa83ac1890d371a6c3d94eab88e23aaa2fbc62b0bed41ce13f80e8a0e300a47f6506f855641b680087131d611866315861892ef0a344bb506b8b1e343a830c201076a41844d350699a2a2c2c7bc8d3e9b9b1c1c6e650678e0e1c443d450658b1a350c5878f78a0c716346a14feb876a3faa830c12d0b41417e2c88cb8a0bb16446914ab195623de465e505b883e3e4a7bccf2503ee07047bc81bea0b3163c2c68cbc8287050c07c827c829f3e7c0a750578b1a34f282ac02100522dba826c3470ce101160108044a08710441e24f6781aa3382150d04d20862c4208cc1190542413458885551ecd372e20890309b1f363c0148dcaa0a72e0c828c58d16fd413e61b858d186541365888119015a0a82825c6f32001288e0138a229d473a8c06a80d719b93a8e62e80d919353a3617c84e71d1a12241ce840b0f063a8c6e4504988e22582366c2f90d26363c824416188ea0a3413d87110e161afc39980330ed236dc07480eb07120e2c2f28161098a10c416d812907ca1d1c36650498d261c4c108827d045608e415181e11825411e11c8c12a087410c1504a2d85f228b208cc2bf095e04641ad504585e209f2821c2bf095e0d6c20e8f670233077c0278118a083009c348503f85563ae281ec58f1a2940ee17c903985563c5a81bc58f19f9365634682391b294076035899e93971c4c80e43ff87fe272a4eec29308ea277271bc11f1c6e3be24eec3df13b937ce10d83df1e121bc43838df2836b0a2c0da49418de61c4c4a041b585f206d281ac11f01d140ce2c68d7ca06308e46d44e378d7a03a24f9c2f9051209ec4f9870b03c638da817c2390421)))) (q (q (ReplayFast.packedGroup 6 0xefc204807b010608941ec81a903460ddc1b28243015e084c55e90bb14952af655e900b14d5292e765900b14962b747708dc71d853b2e53e8a3714de08d47658ee0a177084c4f5474184262aec4f5836d06ca1d040d686e9001e036c583846581b211947d9c301017d27ae0d481a713d53d8e32386e88e83291c55d837306ee08145698f631f6519ee6e187410cf51c6638c8626a16b07cc0ef50b18a9a12c2853d0a703c20d3c14f50ad8d7640d27b8cf7100b1429e0ef826503c1426613880d2a12f15dc2ba8f1d08494236264852506f919be29f867304c216d4337475d872211fa285c3c10a1613ae393875d09d5421e2aa839ca1074204841800ea10b06b416050838fc2081c3f150818fd2003a192c3250451276e1a489daa0ff09b4114507d9052003a3c5c31b060118a63c58628a0931134824507786420a5a839c0270d1939261708e48a0e30cec0c343f785ba0fda7c4cf891c353aa6239828d20e63ac272dc23d1d5136de2398e5b1b6d255632e8fd90c96152428d8504811f023c6da435d8a820d743738184929f25544a746fd83b61bf42f241c180360702837d0691a5e11cc699506988ea11c46a050658962417e2658398a0b70c0c169871ea09309d40675047869209a414f503f893a04c408950398a3613242a2837ca06311142cd4ffd87be0f1a7f9c5a11fdb166c1398dfa9fd70c5c14b4fc78bde16827e0c54f0ca13e062378f809f5f15342124f9985ca0ba42d04f0387260e442648f029eff06ac14e4f7b875e3cde79b859a9e5308cc11c8d3e9cfb06b400749b39bb639f237bc21b14451b3e2378a1e891b107c55441d9855607642c8848c83b31b3c0d582ab005226cc1198a230bee1a34109827f0dee07640f181bc8d9f42c407f80db1d46071436749b38b22163c75189b28deb0aac01486f4936731444d98c528d070cdc3414f1d80ca429a33fc6790cfd17fe33985fe9de306b44d9417f885a05fa728c0151ca132be0328ffc9553019455446cf855603b42c8858f0ee2347465782330e1e0bc428180650ba21b3c0ad4eab85121bba71dc58f166d1bd634285f70dea08cc0ec81b1144538e617382989c3f0bc40ba815a9a8f13740ad4a198b1e2eba4f7c471143d272e14485f6935b0c6418049a98cba19224ccc69313ed25860d58e3883f70ed42d0414385f209ec3868d9313ed041e238845681ff03fc35781fb01fe050c07684510e9e041c7518e3b055e123c7488e8d1725041e24782af211638ec0838b388e9f3e4c24283b503fe15342d084cd096107ee0fd86af01fd07ee7f980ff028603b43a78999004225840fa81fb1842250462a49999d1a1a448548d8292c33a345ca41fb9f260ed40ff81dd130202ac1a481fb05891d3e0a180ed01fe0d9c3698ea318aa1d3c59d46d39f2607fc0ee8981083e3c4a357c1ad1c0d041e237899881ff03fc0a186d30d5e0be40838a1909ce163469c46af820e123c157908b1c0e1abc4d441078052041a369cf1d05f2258469e84e70da627ba4b0c2f912c21374703800b0d5e0f5c617840b2062351a4b0cf870da630bc82d8b768e9b366c77040ff8e9a11bc0a1896101fe266478e8d3c81ff11bc4cc846f135a03fc1ec8f7f185e00947a4474d82861d3470f89cb020d387e24782af2116387c71dc021020d387e78e8b7520b630b24e5c0291c7634ea4ccc2f913311d3678e8d488287387c0a146d783ba077c11582a31e3d050e0a1874d0dae25823a6c1431d5611bc3a689df0e961d5435d89ca9d57405471dc0291ef5387e74681428bef00a481f41438ba2050c37485f68e9f11bc0108f488d9b08cc78f45f78d9a17442288e1f0e9e17dc8004e1f88de3d1c38982f91e3a1a4413d8ced20aa09fc1008013038126b6155848c8d9b174437486cc8d7311bc81c86b88d9b174422889ad1e8e11b423786cd0e9d26b638985f70d721d3a2fbc7131dce0dfc17c827b04fe17da3a7cf1d1a751ade2c78bc8828717446f786e90d6e37bc00581430daf11b4366c65d1441050e7a386d70e260be407f869107b2387c0a146b783561adc3a7846f0d5e06ac7a38f1d0d9a33c23a7ccf30b1e346a35bc13301da1abc3a7800b08a21adc23782451e3a35144d681770472208a35bcf470d6e38ea357c00b0d5d38ee70a8f1d01fe0f6471d478f8a9a188207fc38b0f1e03fc39a46b785f20a2c6e286b71b613a8e03186ae9d3f172c7d74e3b9efe30b270bc65d0b61042e0028009021525de32982130b611afe6ad8f6b17c1159e0ce819f01cd1236238828d1d2225dc758848d0e221c2c35f87330ed203ac07483890bca145c21885669bc3137480c4dbd8f36196a638c18f016128862e5862b0be528661578fc0942b0abc247908a81b7114406d49f38cba16aa4f8cef1195d26ae5ee858d17c105262c68cfc821740641fc822502923e6a06dc04501b6426c800810b0d2200a4150d0971a4d042e08586910042414a06dc04513e60a8409980db20023fb44d589f10b1e426483b8d5693e30034693858d1bde34aa4d5c10b213a27c42c68d5b170626ac00f8c3693e32dfc6ab801f135630ca150c04513e638ec02289f100123aac2c7908d18e2427477382a11516429a4f9c0452092426c846404593e6011484d905e93e7011484d9059143227cc0858a15008a426c510858d1d2e2e5a510ce971735) (q (ReplayFast.packedGroup 6 0x6a40d2857b1bf2295c10d873b07b20e542d8865d09011cee26e81370352068c1e387430d2608341158fc309ba0f1c39d86a10352069c5398ea51ca2290a22ac13708b603543cb8a5709ba068c0d38ae907be0f1c39f8dc1022a12244fc845493d727ac521445595d611c422a49cd8af616143cb837f08120bcc0d181a502a2260e32085b08f2f13740d481a500ba402c575850305e62ba4238808b07b2273222dc4dd026e06a40d289f915d6183c22d805f1cae2b94369902100221224521847108aa104c3aa8ebf14e51b4e0d481a513461194043445b826e1e5c57289f915d6036c30784dd03460ddc0d38413140e0454539848908b61d54348801f0da6290a3cbc13714ae27e4575860f09ba260c109821b156a006c1f881c30f2e16c413f846d0ca619743478af6930704dc4c18ab50356183c1f887971c0e407a4c1c13714ae0db41bb81af045206bc09b8aa106e606941b6829702be260c40082931c0e2bda6f6c3d91df932e60d481a50116021c02f808295c30db41b284fd017e0c04531900a826f27e409b4ac380c2402a538c2f30115298e1b6836500ca0c024dfc2f11e2d25661f8839092af07a46ce49439c361a3426e8711208a02fa09bc943197204da4a1c1370d5e281a49bc289156d04de57081a306da069c09b80d5126e0a241468ac30f02281c5318113022a39541518489149a250c22b87550e2609f417880bf1f2e137453f801f1c35250e0d581a9034a069c23880e101c62c0447c801b017638d453f493781aa2b840d481a3034a069c49b8113022a0a8c24482790e22370c22b845b08e2137458081531ca238bc5268ebb14fd24de06a81a3034e044c5388114826f0db41b9829b0af616042408ae10352068c09b8aad051a11cc49589d706da0d943078301082602fc53384dd01261a5209bc57b0b02120457081a306da0d940d38137126e03740718943026a0c044ac4937851a0a24561857b0b0212041b68365126e255c4cec4dd1f65255e0d281a312de06a448885730af626fc22c85050eaa104c348809314fd24de2bd8581090211c458083ab1ce504de1b68373053615ec2c08481035206940d38b0f08e211cc5808e51149a04dc49b890b00720eac4ce41378ae606a40d181a50af6069c06f815f127e298c09b8e570a0a255a587c1a3034a267c4eb8137026a3712585c1a9034a02ec0af890a95c337b45708b0f0b1a2c2a717c41300c2183a6f6cded1f6e2c3a6f6ca07008a2bfc4b6c3ab06b5248600280030ae6068c0d2857b017e0544282491d96123a9c57e49098352068c490896d121201bc48a809b123924260d481a3034a242404d890692db068c0d2806d012e01ac4b14921921e01ac4b6490f83520694490806f121d0bce77082f29823174430f4ae18346069c84e84af02290bce17985d51d950bce71782f315c20dcc1b2860f00c237b460850b980c2054a80bc11f148d371e6e38a8e9ec7299475e8a369bdb38bc0d181a51bda183c0a88f6302a50bce57082f31c5d3f3e34f8684932b03540a9496d834606944ca809512d93ee606b8dec9c5f3f3c7dc8e2f0352068c1bb8365048629f47e1c061015d183e2b9836d0af60d943074fb99f9e38bc7e180611f71402e0d181a513a13f3e1b28ae10ae60db42bd8301017e14142ea861e9f870ddc1b282430352068c0578fb98b1e29ba566c0090ae615ec02e8acc9c5f38bc770c5d11d97187c5704e2f8ae61614048842515c21604709861f0baa3f0a709c9f9140e37b62b9836d0af60d9406a860e95c30db41bb822900f6020c56ec1a9034a00247e7408380f60ddc1b68229035206940418087001601742c58ad78ae615ec2ea8acd8a0a2af254fc2050b3d020e1bb836d0452000c041456980f60ddc1b68229042615a4004805d00b629dc55e85730af614142ea8a230dd22b422b4c1a9034a021c0028083800e2b742c5407b83760ddc1b68229080a020c03d8569148928560ff80508ad306a40d383b500a501ee0dd837706da08a4202807b042606a40d18a150ad22b440118a230d1a29dc3839016942b06ec10983d906da0ddc1148405151a2bf401086910d1a1d0c3838eca8ad306b42b9836d0af60ddc1b2822901060fe42b48e4d01ae183e18090b88ad3020c6f643cf804e009454443cd80461d32104ca6f15122a7c5668ad7142a2b820ddc37f04260f640d181a506da16142bd836508ca10242b481bb07960f3405f8e13017e0bc41b981a903460db41bb836501b60f3c06a80d91522292452f80211cc21a3453d8707015e08ac10443cf817e0db41b28300837715a41b6837708ca15ec2c2837f0812084c1ec83730352068c1b281bb0012036c1eb80b109fa292453d8e6114bd06ee1b6837708ca08a43c483cf06ee0db423282290376169c2c083730c3e167431b860f07390f3e2bd858506fe1194204837706da08a40d58365001e38bc1e78fb29c27054c180456988ca0ddc1b685690451292e7dc8efc88cb0894232474186da0d94709830088cb01ec041846507b20fe42d3874088cb0dfc2c2857b077e1024041807b08ca292a765c3c7041e3b0e26e82f1017d371e549900b14c92b7655e85d50ae6068c0d2857b0a0a191c0a84abd8b0215cc0d1836d0b0a0d9405f85c1060111960d686e9001e036c232804515d511961b6836508c9292e2bd858506fe) (ReplayFast.packedGroup 6 0x24921c2c137030629440938a650d0e376c0008da10d421a743468707151a1bcc51c80bb00e202842058399073e0e1406f80408de706a40d38a4b026e060c5288013150e119610d820c824f04dc27f8126830300440c08454830704dc27f8a8f034a06a472b805f0306104c532801114722a341bb8365034e2a4c12382390dfa084c232820d129a1bcc4c946fd834a06a41fc808a8de71c1c06e80df006513fe09b807b152e0efc17984ff1c0e1a260058007134513fe34484ff077e04dc6e3468989fe04dc54581a903461bcc05f84dd078e1a243a182f90d262a141068061200d1bce0d481a306da0d9417883011bc601847d044ff826e294403d8a9704361e24543445f8b1a2a6a0c1c1370352069436989a303062a320e1c5d71449049600d82f3037d01ee2eb836d00f60dcc14d40938346069427f408380da262a03dc5d7026e16040d181a50af60ddc1b2807b0386049453280930106294422f81af090e1bcc03580bb12de396404a8241132d1bce2c0857b090e240a22fc137150e04dc0418a510126070c03d85d70b0206942bd848705264074481408380f6024c04183d9026e070c54681a9034a017c045814108aa084c5438a390526384401986f081070f6409b8a8d0352069454783df14a2022c56e8f9b0105024e09b812514ca070c03d8a8d0bae16040d185850af6117c24389030dfa0e2c20487351f362a1c14989d701261a4222fc1c3026e01ec54685d70b0215ec0d3848712061bf41c581bb0e6a1bcc22f8a5100be268c0a08011150e28e414981db006e254a22fc1370386175c2c0857b00f6121c481812514ca068c05d8691079e024c4f48e58824b070c03d85d70b0216142bd812500ce121c22f86fd0826102237ec1a5034e286c4ae89b888bf04dc03d8a8d024a0f7c09341c3826e01ec23a8a8c824b04dc03d8a8d14a2016c0a08a870526104c09241818376268a0a0c0170da5049609b85d700f616042bd8487151a11d4481805b035206940d3895305e61b4c045801700220f645438a39006e389203dc137035206940928a650282294472b801900b6070c043807b1345050609b812514ca1bf42368181152227e438c80bf09ba117c3a08a85133e05023a0c1a3034a27f238cc137024a29940c087411521049e2098a8e824b04dc4af8137151604dc0d481a712a204dc4cd8181152204945288b0b150a1a34388827b05e2140405f4125826e00ac4cd86fd08da060454881a900023ae434686bb0dd61da438889e704f6049409382f1065a02fc22e81c3150e076c2f28fb1006e1c64304892c838700640d281a91cae0bcc0e146fd826e1bf4545893f051a299476e8a39121602ec52880191ca5242e0d481a5034e23fc06f890a933704dc0d481a7003e25467288a38927f1bf409b81811522068c0d281a715160a343a0899b01be24fc5038950933706944cd899f826e2a2c56182f915091d063a0836d06ca002c80583008e8304dc545828d05e209ec38586eb0e82006c00c8a871c5a294237ec13703022a440d389030dfa29944fc889112a62a2c4cf82f104f61c443468741005a005451c499f8346275c0d2899f026e285c503c135150a03644fec06102a127e609b895f851a2a2a37ec1370dfa2a3c0d381a91ca228e400f895f09ba3c04549495f826e02fc1788e4f15151bf609b81a9034a395c37e8a5089ff13fc03281528dfb04dc48180bb13f9060609b85d70b0215ec22884730902060448189fd08e604dc0d481a50176294472b80190dfa2a14498c2f31bf1240e0d481a5034e24ac48880dd1205060609b818115151bf60998451026e15cc0d4857b034e2a3c28284e713be24c4016895e830304dc2bd85d70b02114424084730352068c0d3828d13ae24ac4a98b0f13f22a1c0c086fd006e27f676e8a3893f311cc2bd85d70b02114424081a7051a254c58781a91256068c4eb81c11ce616640c08a1c8307395c1794181898e0b6c146847303061d5438986911d6209ec016832d0252399c0c04183898e0b6c22b84590a6613740c180bf0dc60bc4365827b0252404c388461d8ba218724f5c5810af611f41b9836d0532068c5508af715ca2ad4575817708de27a614989d6932b04dc5518a771f0e2a32491c37306da0ddc1b28909004a36a43488aa720022a8a484ca7314ce29ec07f8a7681cf00e407340439f9e010a352c0db15d511560d481a50022021a09bc13708aa24247dc86a5157a295a490c4711d8d1a964848fb908aa02fc1b683650d4a0c0448fc1a3034a42e2352c13714e6247c4f4890912420bcc22a80bf05e204dc2b981a90b0a2ad4521821b0176083c49187070d4a3a941e08425121d247e4ca891e93d3242409b8ae8932b0054808491f8af616144848067081224841798fb908aa02fc09b81a9034606941b6836506022ba45728ab514e6054c48f83df0436000c4f5492192120bcc7dc8455017e068c0d2836d06ca24841808153000642da490ce131213115405f81a3034a0db41b2830114c626523cbc4dd1c351cee0d481a3034a242473b873b13fa01a44c9473b812a02644f4445b89ba0f1c1e4840b121111564fc813708b6140c22a8ae505e61cec0d5801b03860dcc1b68e0705351cee22d8503026e11545728ae905e6137455a873b0032248452b82f10c82086c34483d90b611cee09b8ab50b02))) (q (q (ReplayFast.packedGroup 6 0x102403a807b004a114405f82f1028204f45724083810629da077c5810ae6068c2c28a5901de070c09f82f3070a00141b985c115450e1603d81a9034a37e44d18aa300b623ea1b9ca5900f6070c09f817714ee016c0778afd00c60f640d481a3002202c4522840b004208266d583c2838715ec03180ef15fa296422883d90ae6068c0d2850500ba2b940e1815105e20bcc1e389a30e7e005c6d7893704f5070e0d481a5000a24c209fc451028103be52c80ef08a204fc0a0c1a5034625cc0d389450b0215ec23f8ff8827f2b9403d841314ee009407780bf05e204f634687111f1103be03183cb01de402453b40ef80c601d61e5807b004a3cc470d406380f6018c03a8caf154603bc109813d14ee009409f8a5900be3f241e98ab708161a343788da91c2208cc58086af15a104fe031813d14ee01d46578083154504f6209807481df018c03a8caf154601ec0778177024f104c53b4107827e041c035806f11f9041e0d481a5034e04fc49a806d11f1020e0af808281df018c0d481a5011602d452c407585e601d2041c07b004a1a2c36a813c80eb018c03a8a59010603bc0838e171601041e0318ae50b0215ec2eb81c3090e0a344ff40ef80c60dcc1b6821b156e385c500408380c601d452c8ae50b020dcc1b6857b05e6020c55b8297126e385c243821b13fd020e0318ae500f60dcc0d4836d034e004c522811f027e385c580829b051a251c03688fe80eb06a40d28a7080c701ec1b6836500ea32bc041806301de0c0405f84dd070903be03a8ae100ea32bc03d8063004a020c1b9836d06ee0d9455386910eaa041c03d80250d0a1aa4244839b073a2aac1cf840b04723f6c77e806d0141018e03a8caf00c6104c533406380ea01ec09380030012018c0a080ef14f5050609b81a906ee0d940d384fd1da602fc1e8848905e2050412381e1072e0a8c0298f62828301ec5378d8f14f9049e03a8e3d024e104c53d412780ea01ec07f812681df03fc539408380ea020c481807b06e60db41bb83651c2a1d5407784dd09fa3f5c52f40ef817e0bc427f408380ea017c36981411c7a0f4c00380830122102c03a8caf00f604dc1b9837706ca37bc70382c513d6091c0f0892304120764794408380be38f46578413121201ea03ac1a9034a020c03a80ef14e2294a077c07506e606a40d2836d06ee0d94179808b01de297c7d680db07c23d221f1cf2707110f860d481a5011601ec0128a4f0e82260c48f40ef8b0215ec7b28e17090d01d6041807b0b0206642bd807507be0f841f18a31154a0bcc22a80b51c2e1a442438b090eaa3d9423a8b0708ae3f5c29e848b09d501d6041807b00ea0bcc09f80b501de03cc07886911d4e1d0c34e8e1715591a760d181a500c2274434e80db128627340a9469d9f7e102c1e28b06816b02d438c413f834a069c34e893a80eb01ec03a80250d221d0c1798e17123a0f141e3840b09ba1cec05f822b05e2373a03ac07500f60bcc09f8029004229bc51b8e550d3a29ac077821b0e311a760d481a7129201a4480413f9d4e385c53f407580f6068c0d281a712d624ec07780011d4e1a8453f824900e904f60bb813d1d8604fa124c2131c2d02d60d481a3034a02d44b58069122d02d60d481a3034a01bc036890681070bcc70b82f3016a092434e85810af6121c0d481a5161224740af84750106244234ec6910e8604cc1b68365133a3ff205ac24900f606a40d2869d05e6022c52d80b50dd2293a05ac13314b60db41b2899d01691ba66e58a608d3b06a40d282f905e6022c52b4249826615cc0d481a50af60bcc045845504920bc405f85050d3a0be452b469d85e2068c0d283df130e086c34e85d500f600a430f8ab28d3b1754374445583520694179808b00f6008401481a714b6291c5698e551576086c38c80ef0d3909260d481a505e6022c03d80210052115452a8a3f07be092410d8ab3122b004c80744558352115409981a306da0d9448a80af016208ac205899d1b9124561798003216e06a40d282f3011601ec0108915146628ec1ef821b0491245600181a9034e285222ac07b004a00840148a6f146e29e472a8a6b08aa1abc53f891513ba293a48ac009000632e222ac07b004a00a45378021146e115452786af1caa29ac4ee8a7e921700840128a369207104c52748fb82ee29da34ec69d11f902d60d481a30d22373c3a1822b0792102c05a47198352068c0d289cf12c601ac48a46fd80f60094379c09b1b9d092603d81a3034e083c4a489cf04921c1a352c1a9034a24bc5018069136d1a760d281a7126a01ac4a444ff80f6009422fc68d0e0e084411c8a60879f06a40d181a70136026447d438582be04fe0128177027d0926077868c847726cc34341838d4a2b92093c41314e501ee09b807b152e060c09383d905e6385a0c1c13700f62a5c2e681830016162a0c1c1370352068c1bb8365030629941c28fcd0b15060e0488127026e060c52881a9034a0ddc1b28a93070a1ba42c58a89049208ec401806b0f7d0e1609b8a9300f62a5c2e5845e8307049c1ec81370352069402f8fc908aa022c5438a390426104c532801f1f461b42093c137024e2a4a049c0d90125049e09b812714ca08e409b812714ca01ec54b8183079e3bc422f4183826e049c532818314a213fc54781a906ee0d940d3838507e2394451c80bb048e) (ReplayFast.packedGroup 6 0xc5432d87a30dba059409981390602420222dc42311ae11560548424884714d4214850a8827163c5f2440d8a4a148c2d8417d835605f21ffc3451e810ff61b5837105350fde1ce8fe30a8e03ba1f9c2bf095e0e6c0ef85990c390fb6296832902dd0f861f08b5d051a2d9a1f0c28905262e021e7c54d072210ec1c24077802206ac48a820120c201dc1e343c9872204de1fe8136878f0ed402a414f9a321644677403f807e053a1e1c03f13b50e1601f8f0286fb00fc8464377807e411a1b9c03f12f50db601f903886cb00fc84b42f7807e0fda179c03f1fd10b2601f90a6853f00fc1ff4237807e3de2110c03f1e39082601f86b2838700fc21141bb807e0fb20d4c03f0441069e01f8478834b00fc1f941a3807e3e0a0ccc03f1f21060e01f8e94830300fc7224141807e39fa09fc03f05ed04f601f84a4826f00fc5764125807e1252091c03f09ed048601f8ae2821300fc56f4107807e2afa081c03f1c1d040601f858681df00fc1be40bf807e0a7a05ac3f1027d024e4c0879102120b8479c40838b4e167a03dc061031a3d7203ac0111c09018e0c58e7b022a0b84098403f80c606940d4803f1cae01d402e801905e6021201fc07501060184077806505e602d4031807b0352069c0498a791ca2291c80b80bb11fa1a1410d869f157600fc0f18124812701d4041806101de1a443a1868d0e0e018c049806505e602d41ec81a9034606940d383c7078a13740aa82f1041e084410e821b042e02fc5358795024a09fc0f181011ca228da080c0750106018407786850d3e1a2c35e80b500f6047c09e8069007d02fe29a806300f606a40d18199034a069c2068237013602641e789070242047c091850f0e523944515408381260f6403a807b0352068c0d2808309ba055417880bf004203bc05880af081608ac26f81a900c6069c7288579148d02fe0418093017e01d40d181a509ba1a34388806302aa0bc41ec807b0352069c72882f302020b247d3827b04fe1e541448ac906f22aca080c07503460694348874302aa0bc403d81a915d2373c52183c50456047c05783cf14e502fe03183f1012502d603a80bf00c203bc05a8a4e817f01ec03a80630352068c0d281a701061374728815514660bc40108dcf016a08ac7bb40b58346069403a808309ba0554178845e8127024c04184dd0346069403a815505e2069c03181a91ca202fc077807b016a28cc08f8ef90d0a373c362869f045608cc52a81e103ba0a8c0f18eed020102d6049808309ba041c17981a3034a01d40aa82f1017e15cc2c280b50dfa109409b40938106041c0d380630352394405f8a4f146e040c0498a7a820f32bc03a410381de1a343888707145e068c0d2807509ba05541788133033229e417984e3016a373c107824f067641c410e8a730dbe1c7c13d82cd04f9024e03a807b0352069c04982f3023e041a077c0630352069c08140bf80ea01840d181a501de02fc0a94137834a1a94487806d00d62622077c4dd010502fe0028f0d00c5020e05f8489010502fe05f8063034a06a472b8413034e39440778075012601ec70d818114f6297405d811f0a062412081ce5101dd02fe03a81a90346069405f806113a2040c34887430162102c70d83c9160d040e03a806100c601ec0d481a3034e0084058840b1ca229246ef8a46817f01d4031807b026e06a40d38e5101de02fc7b18a731c360abc53d8a8309463d0a05fc1a700c606a472880ef05e601d408182f1017e060c2808019159a268a081c6910e8601d40d481a302060364280814103760f246e780991231050603d90170281040e03d86850d86060408f81030376386c58341bb8d221d0c37983c8830701ec0d380630352394407786850d3e1a443a182f300ea0ddc1b280bf0a02060408f8ebd0546386c5838a5d08b602ec1208ec1007d060670d8a48828301d42c085730352068c0d28585034e170449e8905129601a452d413f87560e3a03ac07500c604dc2c0857306da0d9409f8007060202fc76a84b108c2162a09fc36d06ca3ecc03a8063026e3b542608e52827b118c03d41278f86071c3df407580c601d46f780071e1901d61b6806300ea0d9418080bf07963b8a03ac0750c1d020e76a806280eb018c2518ed480c7020c093806500c6068c0d2813d02a60f2c1cc839f0106104c03181a3034a049c032815307963e4c0778ded00e904f60418127012601d40228182824f049c041806306da0d941808399079602fa093c08300c6104c03a83d9073e0ed40778efc81cb047c77c86bd01c9020e03a8127010615ec2c2806308120f6403d84751d4e0e2c01080ef0e5e291c5069008824f16142bd8063081201d40dd86891c0e018c041807507b201ec5848f19149903be485807a810716142bd8063081201d40c0805d00122b5c0dd86890b1501d603a806300f616142bd8029004200945688a4514ee395420985690812004402d89a280eb01d426e80bf05e201ec346871115ca0b2413d8fa7160a0a345688ef1160101d603d808314b201d453b805b00c603bc17989a300222914010900908162bf41ec820881df049c03ac0ef00ea2bfc0498091132a0bc427e80be81df01ec012806307b236b457e408380ea2bfc2bd858500c6019c20480931546104c04140758af6161403180ef00ce10242098a7701de15ec2c2806300ce)) (q (ReplayFast.packedGroup 6 0x13c293852b0a4214b42fc839508d20f542d585b104de084c192806700fa059c09c8891112a079c14784711ada139c668428f9abe050c66f41e7809e14ac20685070a4e148429685890bf216c40d585ab04de0c94033807d02ce04e444687c10866001c1ca81ad001a11a4448906f1136176444c8595108607940f480c10d621d143b98593111504e6149800b07aa1624006846903ce0a3c09c82891abd04e62738138851f0a2466341e78512356209cc8ed11ba232c3e8830f0cb610cc3d0874708e20f9a027c139051e198c02785230a3616c40f384798b120c64324834708f1079e33184f7009f0a3c331840d0272226c0f38589035a06ac2fc84df1122013c13584bd045208c41af84c10b5622342ca85971132222c12185d9070221bc69982351ae9130628e84ee897b103444885750ad60a7c2188476809f103409c8891051e013c23bc0df0fc908c60d5826b0461013e206813903ce013c445857505d604c402487c1086e00ac448828f0cc6226c18a85070b5a217c2ca821b042a226406085d91b7a1ac222fc1ab04630c6411441398cc6079c2ba856b0b1206ac09c823088630bac003800b011a021c13580491bf504e6147866303ce10342c48007001609cc09c843105d637ec02485950fae17d4144829301c6238429188cf010e01ac5ef4431851e198c09c80dd0ff104e633a81e704e60a3c331840d0b1216542cb85f508be230c09c84150f421e8c3a38431119a148c07188de88631b74186819d0aee141c218869908ee0f940b2877309ca237c28d88ea88ef019c03587d52132012406e87f682730a3c18681e703c615dc2838565096e12f426288e511be1fdc1b6852305d623ac4668dfb005601243ea841500d61e843d186970dba03040b28259027215fa22fc507000e002c2ed845f0986131c25f87eb117e0bac2918dfb117a012404387c700d60a245ef428f83ce10342838805051e198c40d85950b2e206440584c308bf0b5c3b785db0c510a3e0f385750ad616240d58663046316ac2d6851d053e09ac260822883cf198c206828f08ee148c28d84ff08be226c4028843062a06740f281e70a16103444d86750a0e16240d686490cb20d1c3d2872b0462090c437450b881a20141b1836b08f30c04099847888bf13fc23b851b0a460a3c283845f03ca079c2d88589000e002c18c845b00ce021c324826d068e0c0409982890a0e06b4285881b0cea0c3c32c879b0486200c11a823115de1c82285c19d061a059436e86d90f4610540d68243110608d41188af10e41117e2c488590ffe0c3c22f85b10632192432c83470f460c0436e813302c9117e033821b08be20fa27fc47709ef146c277c5890c9d13ae6f2830111460d0c0e3887889bf001c200839488ef11dc20685890bf20a3c2ba82931136201442188910bb2037c239847511321f946d2812d05de3b7431b8e291a9a137c0e68e9289bf15d42b58213043616c414f8be288ef0a3c20684df108611dc3ff44df881a07940f384df09d6226c07188e089d7067420685070cea0c5432d87a50e560cac11884eb035a090c2588f6e89d721bc0718878896306b425844df83ce079420685890bf206b4402881b102206c418782890cea397c4008af50f4a1cac1958231100612c6131824285670ed41ad428f881a0a3c42187ff056611de071884e85671034147884310b20c3c3ff85770ad6141c0d6800b0e92148c28d884b10a60a4c32d87a30dba0a246948d23034e11dc6908d2507be139c0b2428f881a0a3c149889b100a137c28d84b1112a04cc09c82b31111137e2eb840d0aea06b444885d901be22643f2812d1b4a0bbc31b8edd1c5241ba258c5890a36193c291840d100a0acc23cc40d111a226c18a850705fa158420a885f0f46116c36e806702c90a3e2068589001a06b4005828f0962148c28d84df051234a465a85f502b2054c2d885ab06320d14137847889bf103428385891136201418a865b0f461b740b280670436217c22d84c18632193a258c40d0b1200340d685f9197634a4144889109622c0c200906e896310342c485f9000e06b41ca852f09de41ba147c40d0aea15ac2c481ad02660a3c14482f9100a22240af82b30bf222445ea829f080614bc276906e85671624291851b0c920d1c18083190b610a3e20685070b12001c0d6800b159e34a456585f90bea11dc3a485230a36349469185b10b56139c137881511da2254186815f051e037432d8bcd0fe61e643d28087025a3694177871501da030c0d4832b0e560acc12888a71ea221f224ac28b111111e631980be88bf0c6422d440d892a0034005845f0a3a3dfc7f3831708f2162432483470602054c206856b14422ac2252c9c90a71117e23c845f0b6112562c48479081a3dfc2f982e9035641da245c095100511e60d586670539118e434806f11911186034806b10c9117e7bf8667063e10342c481ab0be60ba414b445b8356117a206c1ab0a46149422d8067081a0c7c22fc5ab04de08a222dc51b0a4e1494291800b0e92001c0d58f7f0b6216ac2eb85ef1fc20c7c137836105960b9c114808708b6205440d87db1032131c314865488b7175c2bb856b0a0e0034005819d08be118446788ed11e619dc2638e87060204cc22d815288c3175c28383150cb61e8c36e816502660c04743445f801a001c00587f30ff2) (ReplayFast.packedGroup 6 0x36342da80f109d6071c63c452d89520e72295c3711e1e00ac068839d09db06b4005837106c213b2294c7c1111e06b4005886f0166071c04c8b2c89d71f8c01b87be87af0f5c5b544e18316044a1ebcb7505162d6a07bc633009e001c0d681ab05da0ba417182ef06e20d8442184eb0c5e14a442680f70ade14ac0cc82430ce2210442d85bf16ca14bc5bf40f785da14a4426862f0c6614b427582ef0fbe067c174884305c62114027800d001606ac16580ef0a6215942c988550cf210b42b4811710a203dc25d851f0252182c36386cb10b61b7c3b285490aae0f5c429881f0a6a138419b81848ad3215442687df108a00340d681ab0a9e154442d8113103e16d40788c8518f20ab428f4565800e06ac02b83e08a5314b417482ed108618cc17182ef0ac214a2296c4eb05d20bb44218633000e0b8c17784cd09ae015c2964561887a10fc2cf4535992e319c1458c808a5f0a2c5ce452d8fbe00340d5811701ee13fe59e8b4105162d12275c2ed05de1f7c27583af0b3e212422684fe8a5715bc3ef8845001a06ac1b0811710a203dc28f860b0ce2216a275c63505d20bb442182ef05c618cc294839d0c6a18cc31782ed05de0b8c17488430a52213402780ef0fbe211400681ad06e20d842a8854f0226207c42d80f109d621242c988550b6a328464282ad18f113ae01581ad00160e7c01c859f0f7613ac7324529809e03bc2c481030f1e1f7c422804f001a06ac07781030aaa153442d811301e62144292c60b0a3f321c637828b1945143e15782ab16ed142e01d87ea8a0f06ac28382ad05122da2283c1ad03560a245ad44ff80721eea27bc037007a1f1a279c54f0c9111de4028477112113c642081b110b903de42280f710a103ce07988a501e220ca079c0f301ee209a277c0e101ba2042276c55109d7090c05b44e58156363226fc37106c2090a262c7df038e1f8a260c86100fa201a25ec85d00fa200a258c2f50a860be4250c1850d3619aa23cc67904be1c7a234c53d0a8623a222ac5dd05ae1892206c40d0a8e15bc027856d020615542a68455001a11a408d828688d3162400681ad058e045417082c306821942231c3411ebd1156206854d0ade013c2b681030a8e102c0d680ed00520b1c234847908aa30dc23182f1048a1a0443d80fd10e111e6119823518a511a6206804f0ada070a206c40d0739118e2c4865088ab1624155870f05e21942206c00b08aa154405b80b104ce153c2a28589035a10343284455835a09141ce81ad08c630dc62984ab046a1152231c39d035a08cc43b84111aca12ac22ac287058e10c61558870885306b4122440d8686090a203c3af01dd100e00681ad022a3d8408d43e78b120034233854508d10f962c4800d09420e742a3846a850f06b463e858f19410a0e10d8f3c84a3038c07087da844f16240d5829d05ce423a0b5c4432061059e1358dfa809f013c291852502ce16c4005804f0e92149c29285230a360f9c2bb856b0a0e162400680070632116c3248067010e0d1c180813302a605ac22a8227101e206c40683c10a6a0c3c3ad422782d6013c292852307ce141c18681650db61b743a387a3082a233c46b83c108520f920b5c04f0a4e149428d83e70a0e23b440a830f1ba9059e027852509ed013e331804f081a16240d585f902ce118c26f843282cf089c10982510356103400681670b1217e4027816b102233fc0d68cf30aee002c2d8851d1606101c1fa88dd1a2e2f2c68884ef09ce01a41788cb10f9a3e9c0a98275019e062c636422784a20f9c0d5840d02ce16242fc804f02d6204406e87ef11c233fc14381ad19e6141c434865b09be169c3d18d090a5e232436e82271796057c1ef8cb109e63442113c81100ce089c2188165109e04cc17c84eb116509460278589081a17e40b588e10b0621a40d58cff07ce0a0c1438ac5158206b467985070cb616ac3d2851d080e13bc178845f0e0a0934154872a82d7118c0b3816b081a11e40d5804f08c616242fc8251080610cc1f388e10bb6237c28e84b109e20a3467d8cf9194e16ac4ef8595039e213a258c3e70356013c231840d02ce16242fc8251080610cc470830f0a0e204403381331ba911e61f3804f035a06ac1468ce888c7162400684ed08d10946206800702ce12f42c485f907ce013c0d584790a3a380421988e1102223242318675061e176c0ce806b08b616ac46f87cd06be0c642ca83591166213c01582d3096221e419782510df511e60b3816b8a5e0f640b583f508020f9c02781ab051a33ec67c838319ed05ae1f385df01c6206a0b3c589081a17e41f3804f000e06ac295839502ce33dc1468d0882cf1624006852108d2001c2958395081a17e402781ab08f210cc46483df02ce12f45e541678a4216240b5816716b112f61f3804f03560a345e144798016148429583d50b1210342fc83e7009e06ac67c828d1a210f9e1f3804f081a16240068007035614a428f8525072a11a4448865f08650f9e027840d0b12003400381ab07ce17e444884790a5614841ca8469086511e620683e7112216242fc804f000e06ac23c83e7081a003444885890bf2013c0d584690a5e100421944799c0213b4219ce991a0a11d468b43e78a3613bc2068527100a148c28d84790b610a3e69081e78b1e353a09cc3df1225013e20685070b120034003800b0356))))) (q (q (q (ReplayFast.packedGroup 6 0x45426d865f0ad203b42fe88e9107a23dc46c853d033619d43528301062e0c6c44e881d0a321a7446384430246038c471838d0c3211f234ec4b708561a72352c675009e13ec0a5810901de207446384270a3212dc34ec7530e491a6e41688d1094311a419f84a08a5314a42dfc9270b7e16e447845ff91a620bc46c84b70bfd1a060d589a08cbf37dc2c48621006e192c1a085b1063206a422d45cd8d0230a22a5c54b068a05340ca45878a9e4132174c65d0b9a17cc2c382e90cbd199e0e385b91855152632785490c950ba618f82e90ccd1a661a082c28d1f05d424480f301fa1f9a344c5750afa10222a1c54320ea19a228ec51d0a0a15bc20446819812308c5fe80ff1849197e32e85ad0b9a17cc2c382e90d02160c7ec8347062e197a340c5cd0b16013c32e85f30b0e0ba434085cd1c2e19742d684450be6152425f46818c960c5c333c789052d197e2e380be857b139c78042b9857a0ae405f465b85f2195614589391b6118d60028385073518ce158839a8ba71ccc6e189c088d7174c23545818b0225dc5578e1085cf0b9c79c410b80be005c0d5810b001d18c60d68045001d18be09f8394879f0eac1e746299a2e0a3467d461d8c3a323c2388c9c8c3b11cc23a8c8a8c1f31b41468c628bdf1eb43ac84928bdb068434c45c38646170a2f1c6731be10ff61fe81bc8bbb1da42f145c385d217b414c45c1867e19aa252c4a502c904de0c18545026d16de00d82368b6b1114077459987d203ba2c3c5cd0f511616315900d0b4209cc10245838b9a26a220bc4171dc9160623982930d1d0f3e1cd83cf073115fe1cd90b1073104f606b813c879300641e440419f9e01022bdc08b0b62382c1f645799cca03442b9c4470b5d0b16162835f053501560ff8054813f007c05d809f0d090bce1ce8fe30a8e146c17945638512357c2388d5085f70c0c13b85630e360bea0a0c343028113b673a84ed093606ee02f81ba85ef0c5c17b45698a8e10ec07744f789ae18da1c2c54d0709095600a84851dba27947c984c90a46153412a80ee877711bc7c0828b07123d1c39887130ed609e4052c6090bc9024e4b28e7080f309e4715903480ab07741dd80151dba27940498055088e39f4052807909ed09061af836b048115960ad815306363cfa2b0cf850725154e145821b1c4114de20883df078914d616e82c306be0a621a7cf7d05760d3c089419782a6065c0ac45338436271a297c36b06e20a62081c39d1fc6040a0e0c353038114861f6816f0a42193225ec53b097905ee29d817a886b187c114403b886a00ec701452585d60812285c5370672180c3358ed70c4d059628c831502c913fe1af836b048d13de13380ce89db151c21244e58b563f7c2d744c1855a3ae2176cdbf1fa60bb47678ed4897f18c407744bd8c0219aa22ac5eb0c6d10f625f8454885b114c2998ff087af03bc0e184ab07390bbe1b580d283df0bbc26d812e832f0d140cb41c18aae064a0dfce191c6905fe26d82ef0c6d05ee305866a824f184476741179e5230a207bc317068602fa01fc01b03ba077c0e081bf069200fa02bc441213100de17482e305de18cc07b812703de15bc2b685550aa6153408b805702fe1624310803701e61f7407e87f0806f06ac0bd83d7006e1f943fd85250fe10f5e0d587d90f9e14943e0417b8056013c1b8817a82ff00ac02783710fce00dc3e1817b8386034202bc1ef0ada18cc17181270aa616242a68621001a151c23582ef022e155407b804f000e0bb4174817f00a2015c1dd84e50b2611f40bd87e7114e22b445288711152228c07985b708a6326a0bdc5890c4206ac0bd81c7098a21bc442887b01e614920bfc1ad035610b40bf83d7129e2cfa216c1ab0fce221c07984fe8563135c21e80ee83df049c02782ed0c6a158407741ed89ee142c3da418f9a8a0a2c693412789da3c3c319804f000e06ac17682e905c60bbc31a862f01de045c0c781270b26015c0bf83e1110d05fe1588f05168d049e09382ef05c60ba417680f709da063c165836906e20d840d68243098a14ac0bf81c710fe097c21681ed03de1be43bb85c283db071c43781ab09e206c411480dd097905fe0d58887115221c412f817f0efe1bfc0f781b110c208a406e84c0831f13b407b8633000e06b40d582ed05d20b8c17782cb06e20d840c7888711420f5c02b85931152097c0f686f90eee05fc1218870831f049c787804f0c6a03bc31784ed000e0bb417182ef06e226940c7452990ee23542db88d88a1f0034003800b210505ee02781ad08fa41bc3f788e310f205ec46d4117801a044c2a88116831f00340d680d116d6143c59f818f0225049e787804f0c6a03bc31784ed01ee18cc00381ad001606ac17682e905c60bbc028812716d60f5c44385290a1e36346388b3e824f14d409342b1835a143c1588b82824f03dc1718d8d024e0b8c07b8d8d0a560bbc176800700a213b431981ab05d214bc443887101322ce4595828b165d14be0d583e10a5114ae45081c710ed131626287e689db3c3c07b804f05da0b8c177863501de14ac27687e70fda1ed401d87eb0b261fd429a8d8d098a14ba29ac1ad00160dc41b08531848602ca297c1ad1b1a13ac2dc8099185513b6787804f0c6a03bc29580f7001a06b417182ef006e13dc3e187cb0b261f4c1ce854f0aa213b43ec81130f72) (q (ReplayFast.packedGroup 6 0x1b8c36f867709721db43ac849108b21d54389827906060b5c38f8625045a0a2c67a417f81c600340bf81898562046a0bfc2f1028204a4071814b0282038c0d682c70252229434782e7110e06ac7d383c282f70a0414285e2829711a40d682c7115a17043d886e7067e31f4250818902660244119817b10e10506094819b01c600340d681ab05460cdc08d817f11d203f463e82a5033a052c09981e510da090428f8141113909060d58c6f042a2a742eb865d11ee0c4c7aa865683cb06b463e800b03560c644d6836106c60d0c1148885038e08cc42d8c051cf237ea0a5c2f111d211b42348c61030a3d0c37086e3193e1e6c3b682410bae052c2f581e511e9052e2c4864911ee052c29c881c848306ac63785891946147c6e2865509ba274a0cec5890356192c45d827704be22720bfc46d08d216240d681ab0b821eb43b6819d18fa31bc250817f054a12c432588b50ca6196c65185eb1172079625c8624833b06b40d580f101fa0aac3f88cf505ce0a24449417f88d217043d886e7066e06b40d58c7d18de12840c48133012208cc0a0817b051221ba0bdc1ad06860904180414183560c5c1808361052d04a607181ad035620cc41e817f1062067416388270672182c0bd87ad0d96098419e81410fba03cc25d82d1025231f463781e90512207c41282e51fd50506071883d02fe20c40ce8261067a20cc0d682c7104e0ce40bd87b30c1619cc173882507ca06b41638827059a06ac54c8c7d18de0a14395822d042a07944118821103e0bac0a043e5906606b416388270c1606ac15583c3851233d219ec833035a0b1c413860b190e03cc3ee84d5066706b4695804f1fc60e74077840d083a356a130c833107a038c0d6819d058e209c19c817b0f66182c0bf88310ce616240068007001606ac325907d066603cc3ee82e7104a0c0c166827715f634ac680872b049a08540f28821103e16942928049106e09843dc433b809e0fda199c00d0016001c83e81ad058e209c0d58c8704ee209412fc5f1053906760bf8831107a19cc419853b01c616240068007035a002c07684030236045441182a305c2135419e82270c96194483e845509ba20e430084b9097a1eb43d9876d0eb212440ce8d2b046a35920cec1ad035611643aa871304f20b5c181862508f60a2c395822d19e905fe41e883301c6162400681ad08da119c0ce817f0ca220d4229825f058e0ac6762822684bf20cc00681ad0236209c3058d6103df350c1558c9e833b20f441980e30b120034325883b033a00dc113811b104e182c0f785d70bbe1a0441241ef88da16240d581ef1fd617e2113c1ad0d31067641d846d1066162400681ad0be620e42ec8601033a07bc231811a83df359c0d68d49058e328c1558826833b00340d681150fba0b1c0798ca282ff00342c4846d08ce20cc41e80e3000e06b4005864120fa0ccc0bf88390c0212f43d6876d087a20940ce81150fba0b1c079851308e6327a0cec46d044d05fe41e800d1066038c0d6819d0c1605fc413419d8356170c412800d0016001c320907d01c6067408d882704ee321c07987dd090a07ba0cec00d01c606b40bfc2c7022a19740bf40e38b120034003800b0bfa18846fb803701c60e740ce8833107a14ec339825f106212d4158864120fa0ccc33587b10c5a151c027856901de20b421384410a2217b43dc42b1896a20f429d85890ca220d418e8341060214242299085026613a40768fef0ebd097e1ce80e31bee013c00685eb09a6097c235848084bf134c2f5804f000e151c2b482b101de0e444ba419d873a038c6fb80370b1218842fe804f001a097c1a4908501da045426d83c307ca06742a3856901de0cec20c88e31bfa04cc2504419801a045401b85eb0c1906762fe85890c4237dc01b80e3073a097c0068349210a045426d83c307ca03b4027865108d60c741808133094206721e1c349210a03b40278589084e03bc2a38651063a0c041e183770266128447884390fb10f962c486211bee00dc12f8349210a03b40cd80e30bfa0f94328831d06020ddc09984a111d223bc47884b50a1219e421643e5801a162423684671bee188401b825f0692421408a84db01da11a40cd839d01c617f402786410a8e15a4077843f0676141409984a10d3623a445d88f10a2212d419886790cf90cee0d684190489097e1ce8df701c61624027825f063a0cea12fcdf7006e162431083e506824214076825e87cb37dc1ce804f0b120cee32885470c65097e234839d01c637dc2c486210bfa013c1cd84d705620f942a3865106820c0409984a111d2221419d81850dc61d6424984b5033b238c2f58480824707a4615410990de2104084825f04ae21fc2d2885c821321cc82d884081c737dc01b85890c4217f4027800d0c9619241a0908501da045426d865f0ad2038c1c68109033a13ec09188c511ce12dc41d44fb8ffa204c0ce880b096f170425b85ee871b052c3c5419d8ab60672091c0e3009e16243248df7001a188401b864b0682421408a84db0cbe15a42fe85190212048c0cec55f0a7614fc2ff88c0824737dc2c4864b0c9218841a0800d006e421408a84db0cbe013c2b481090a320c540ce80e30ce603b42fe81230b8237fc3d54123906620bc34e882a8213042427d89ad0b2616b2071c04f0b1219246fb800d0c4200dc3258341210a) (ReplayFast.packedGroup 6 0x3f42d685af01c6001c070804f0b120e4c06084cd024e3b3c0778651094e0fac28e40c1800e014c7f9403b850e00ec060826b04de167a06fc04f01de10ec081859b13e605da01dc03b050e001c0298801033a05340d5829d01be3f1c43440fd81c2013c32e82e91c2e16b426485b481830a1c003805301c215442c481ad035603f421a845f06be0da433282050c960304088c1270b4103060708fff045d00ee01c8287000e014c130811101c215442c481ad03561f9c3f587b50fb603043f080fd0fca0b34186803b086a117c1b486650fd208143fc832d0fbe19d420a825d1ea900ee126826b04c609bc3ef84c500761fd207ec1ab063e05f411440c18fd61ed421b87db000e014c130806901fa05343ef81ed059e03020a6c1ad03560b940be820481fb1ed43ed806904b2084c3f58437000e014c13087e502c607b43ef80fd1bf60d841b48037032a3d143fb80910fd219dc05e869704a503f61b582651e8a143a01cc287000e014c08881ad035603f401b803d00721f9c3da87db0fca0b34186814d00d2058c0f687df0b2a081413287f50fc60cd433f414d850e03f401e814c80730a1c07e803d01c2044401c814d829a289c0f2862b02ef00dc003805302ee16940f74177800e014c0d5886310be05dc1f041e581c2133401b865d0c6d053607080dd8aa20ac201ec0e1006e15440d585c3052e289c1af8ffe8073154402784cd01de109c01b800700a6098401c888b110e20143e0803d05a201a4060ca35018100e60038053029a00e440580690f8d00e62a8804f099a03bc109806d0876111418582d504c20c4406e803900d20b6c17d8507101e205c15482ad0c2219bc40e414d800e014c0a681630072037606e87b682c706ac16d82891631053606e880a81fb04cc143800700a6044416082e701fa3fb4172814d0fd6202c06e888a829b0444143813305820b9c07e800700a63fb4172814d0fee206406e8898829b0444143800700a604cc16082e701fa3fb416582e50b1209cc1b48435033a0c4413086770986058c18987b505021f9412c812f0fd205343f9850b0ff6079415385db0ff10c4e01c87b701ba1f02188c7e7100e0374443416385f60b6c261867704c2058c3da87db086e030217dc1ad03562d6c10d8b1a85b706ac5ae821b1639058e15582ad02c503f6003805304c2215c42288490fbe1eec3ff867705b600e421b80c105f620fa060c1ad0622096403480c1163603f458e42fb8b4a169c42c884b0a2a0c5420a806b20350b9e1438faa85830a1c2cd40e381c60df20abc45d02ad0ac61a98ffe854f1fe425287da850f03842a8804f0996101a088c0e10aa2013c0d6800b02223a041a582d9050e041c26580ef089614c2143c0e1022206b4163834b05820b7c30a85a0831321344fd818881c7001c0718974807b00ac01e803910861f041388dfa81c33f8c02780e1050b259c07742818fb61f8403487b484c306840cf87b484bf0ca40a040e1a10e0382128c5a30b39089e113847684830a2468d422f8b1219742fa422d8b46166a113c25109de1fba0bfc1ab1c7101b6036817f10c907be0b3859e828b16240a381450ca1062642b87bb0fbe212c42984c703110796006800b0c7618f40ac419d9002217c06e87e082ff01b40bf8800830b112c2cd406d80da01a40c2406d8f6e01b440641898342108a0a0c589028e05020c2c7c902ff118403787bc82f709ac2cf41778f7a00e43f0414b835a09a41214141828a193a097c32d05f504a63bc8f8e81fb0aa44d84099835a03f45fe4097812e208c04c87b8812f026c04b87be8213002c0578441016d040e21d843f0b550386070804f07360ec408140fd846a300207dc1ad0016090c1228267016103e62d084490b3903ce07c81ad01e6308a07cc1ad0466379a079c2351865038e1fd839081c3038407980e30b1206b407d82c70736042407e803701f226a427b41098c02182445640fd91ea182c45540fb81c6162400680fa81c303cc0718589001a038407dc0fb023503864748589035a06ac16388a50c0623941cd80f9006e135c3248455090a170c46d812f112603843f840f98736135c19d40f3825211a4071800d035a03e469581090236321c079814101fa0a9c3f888e90b821eb43b683330966136c31388e4828303e4071800d0212046c6438129114a1a3c1cd84d906650456027897c8213038c0d68589001a0b1c07dc11505c2089c328800d02fe045207cc12901c600340a080f9031206b416388a5029603ec4df40f9801a162408484670252038c0278007035a0a8c08d81ef050e03c407e82ab0fe203e407f81771a6a30bc1ca839307b2110c26c8e9b01de34f427c84210ab103e6094846901c60504178800d0546046c14380fd11d217043d886e7035606b41558cf501f20cdc0cd8fa90d16373c6d78239045e05ec13d417f8736136419d41418b1219441cd83b10675042609484690b1200340a0817f0c96061408d88ad114a17043d887b30f4e1b9c44f84b10d1e0b9c4438303067e19cc0cd82f91f52024479c82cb05d63634395822f021106162c4817f0ca21374325814108da04a4071800d035a0b1c0768403022a0b8426a82c308aa0cac0c2819d05f222ec43982350466150a0cec653035a06ac67a865b0cba35220c2c469033606b40d584a1030a23a444288bb11ea))) (q (ReplayFast.packedGroup 6 0x1334267803a810f031c0628167010e0d840a540c580d600f40638429018a0384027859f0b421694266808301dd031e01e80c700d600f403e803901c2013c0058109016e153407784cd0b42133c26481ad1c1a089a063ce65018d021e0808166807b01ac0708007001600f42b684cd099e132c02985a10b36059c2d285a706c2021c06f8ee70ce1040e11a8c12819308d4616403d81c203242d2804f007a041c2cd865d074600dc093800700d6002c2a680ef0876021c0d481c30072013c0d6824506aa0bfc4be403d807206b400580b1048a025406485a5020614a461981ab183a01ac033865d18a20a2c14e803c820703242d280e1009e153c07781030b52113a081c04f01c2153c20340e38cda19a441c8603104d0326027808301de171404180c900d5037e2c48649071a192a064c29f0b55025e07084cb012d021624d80ee810703842c4854509e501ae042806b0b52025c04181ab00d616a42d380e10b1208c413585490c9608a41af810c818f05dc2cd409781c2013c2c48443030613cc077408580d6169c04280e080d706ac03585a504de116c22f832506be025a054c4cf044d025e2c4864b0c9e1524070804f0016025c1e9810301de126c33840978072002c006815101c2013c2828671009e125c2e280ee80d706ac01c80e1091216240068007001616ac4f984e5064e032421a80af06c609ac035854d0a8a153c32885290b3e0c041cf8153158e0f9c1ca80a9012b025c41787cb012a21da054cc51187a3e04625406b81c2013c03580ef010b1334265859a80d706ac4f985890b560c9c21a852f04d609341b1803909ca002c06480af0426038402784270afa02144d681710152031c03580e30246037c3dc87bf0fa61f040cd8331047219e409a40df8072025c0d080df06620254401886f10fe0c34169867e81bf00e4070804f106e20944178679020e037c0978e49104d048e09481a1024620dc41188250cf208e4197813585a60c0c6eb41298f7204d43db4123826a122a071c8290f8a0254439406b835616ac193804f02e20d8c4d680c909ca038c0918ba5182a0be440487c500d622ba091c1ab0a5e09ac1b8804f035a048c0f480f90b3e30ac09381070a51048e5978b3905f21252071c1ad0356302459481e9180d031e40f87bb1082212c42a8843108e1ffc04a8303026a145c0358a108153001c4c74085835627cc2c485ab064e10d4297826b00721394064821301c2013c65780850b3e041c29480c7077a013c083839f001602bc0d681ab076e03e405483a3019e025c447852b031d033e0918b36818f14a440f87bb10b6215433681290f5d02a65b28d0f1a0e2f2460e80bb00e5021601c800d001618f431d815a807300e406380e10aa2013c04280ef08960e62042c0850152051c07084cf099206ac17480cd853a089a054c0e10996133406380a9010a152c2a8804f0b12002c7258f750932192c282822d07a5031e054803901c21544027844101de031c24e8e4a818f03842a8803901521104042850308490216063803901c2154402780cd144e0d4c04280ef0896113408640858152031c0668a2706a60384006800b0aa205040428196819b02a4066803906a6038473780c70aa2013c00380cf1cca09d40cc820301c5051623984751a99033e06680a9074a00e41a980e10aa2013c5588fff093e061407740cd818e03842a8804f0b12194406680ef0072113422580cf0242040601b859a819f113422582710b3d033601c80a90b1219441a280e11cde154402780070afa040406780cd04e20662080c0c7028a001c05480e10b1219441a28e6f099215442be800b009e053457c808d03320404113414d81c2132c266822c818f02a407085510b1206547ba83450ca102a607080390152417c063413782de089a096c3691fe500ee01d8226819306ac193907e818f00e40708551009e03bc225844d0192031c0b1410d9ffe166a071c00d001602fc090825f02b100e607180e10aa2013c01c84cf01de0a1c79b40e381c200e4086812c807b1f041b78896807303842a88589035600e4071803d0b860ffc09b40e3850e001c029803901bb3e647f94085893e19c201cc039050e03842a8804f010a051406e8f3701de154424d8ab0810b00e41f68039050e03842a885890282021407185f5022a04de158864a81c70504071411189920532071c0e10992013c2c4800702da25f4243864f026e0e42042c00700a603840278589035a06ac2fc816f12fa0dac1b4864b040a044201cc287000e002c01c8087010a169c0bd80e282ef00dc0f7403b8b1206ac2f9829c807306ac01d80390539053622e8a2908fa0fa41c8403980760a1c0038053029a06ac01c85c30b4100e60708551007200ec1ff8287000e014c0a685890016192c32783530b3e3ffc2f9836d145210fc22283d281c7001c0bb40b3835a06ac071403b816600ec003828702ef014c0b1c1ad0356166c071c037153d02ce0038039050e03842a8804f0b12002c11384c901de10fc22283d307221d74514848701c617d43308f450ca207047ba84a71f1a02ca071c0e10016154402784c901de111421f83d3145216242f5864f0c920d147ff403b80720a1c0708551009e002c1b18195007609cc13480b3087e03bc26685a0807700e41b58f4501c215441b1819306e200ec109828701c2) (q (ReplayFast.packedGroup 6 0xe4070804f0b1200340d6800b035600dc12280fb01620d7c1b0834306a20a640368651007a03bc1b680810a0205bc02780a901dd00f62268572806f00ec01c800b035602dc01e8133009200dc025885d104621dc43887bf03360cdc2a0842f04b2061c37286df0d2e02f40348803013201ac437830b059a1c7c5408a75051629b204cc00d0226086c059404b806e012401e8133001600e405b803b010e01f402582fd013205fc447882510be1f042a0824f085e41c43728697043602f204cc00b016e021c03e800d000e06b408980991142221c34082e50b7a014406788448097002c05b808700fa00340a8804b013601ac089809881372224103885e80d70c840bf403781c2013c01b806d00d5013611a8c3c80972184103889e806f002c01c80b7007a0124099800d035a0bf402582cb006e026c026817f05ca044c0638099108a22842de81c91855026600580b701e602640d680c5055616f461540c7801600e405b800d022602cc01d885d104621dc43880c711021f8c2a0867704321a0a059c1ad0356304c60a808708622fea04dc00b007202dc02481ad03561dc40258037009200f40058039016e00ec03e885d104621dc43880c7110213c418585410cee0bac34187e280fb03cc145807c809b002c01c80b7007621bc4478825110e217c44c808703360cdc2a0824f0cee41c436f82190e3d012e024803d0266002c01c80b7007606b4340812104e209d4025804d00fa021c1458897111e221c3338842810f06b40d58103183901f60d680c918a1013642e882310ee21c4437884110fe066c19b8541059a0c2c23c86df030d012e0d58c1501e613c44374049807a002c01c80b7007603840278095010e0124079882310ee0e6419b80970a9e01b429680c701360134340812100fa09d416685bf009501360058039016e03cc070804f012a025c2a7888500da208c19b887706e20b2c01b8e6d0096220403384110c061afa024c039010e06ac02482770099012601c8087012a00f400580b700760124411887710e60cdc05980c70136012c16582cd0d0201f2063c03b10ba093412b825b0242210443f82031cc902ce01c8873012a038402780b3010601aa059c039012a002c05b863d0a523e4c732409b90ba06ac185804d853a01f2025c039104615040cd80e1009e178c442854f0b0e18f43228611012e220c43e888110ea19d4286842b09861ca2024c039010e025401e8aa90076038402781ad035608e419a8049009620bc410824f009a207c0e382cf15b634e4678840f0432178c1cc883d0a9e025a026c03b0072208404a80e104e20484165803705d60b9441c87dd00fa19dc0cf84c706161c7c3c987a70eda038c41e85870c7a17f46e9883a809708e401c8087012a00f400580b70076026c433804b009a048401b859d04060614068404d847202540d681ab04e214bc426807d038e06c4678404b807200340d68e6504ea048401b82030b42213402581c702261fb40788c7880930134414403d80720384027803d00da012404a806b812e0e62026c09b11610126024803d00da002c01c80b700760384027800d0356013460a80f31816217441188730276086c43e8ba91ed628a4282839908920492026c03d001600e405b803b009a01ac059885d104621dc4388541066e066c18281ad03560be46048c0714d2061c15282151db102ce0d682f9046a3022035c8730b7a22c2026c1ad0195012601e800b007202dc01d81ad0092013403580b3018e032e6078c2b05f221cc0e9889e8167002c01c80b7007630cc0798c0b0166208c09d887d0c7616b2063c0b3018e219c1038876818f031c435820710fd031e0d585b910e209dc14e886e816722dc43985b9116101ae2c481ad0a52186c6078c331856408c629404d801600e405b80e10b1206ac3118037024e192c2948653181e30cc60e8c5105f201aa024c03d00da00e4070804f012a025c024804d006e049c1aa859f04e202fa026c04f01c200f40368039012a025c2cd4049809e038401e806d0072025404b858906be0124191810d0c9501261b4836b009e038401e806d0072025404b8589001a001c2cd84cd024e02cc077864b0ca2167c08883290092044c02640978996112c077406d81c216242a28fc0807b00e401d803d012e16bc00580b7000e06b408a808d209202540368ba6818b002c05b8877105e1fb40788098812f00f407080970a9e020c2d18528812f00f4070804f012e03bc26484cf018a0c041b08681026d031618b831b044d025e2228529068e3ffc0b54081899a133c30d811320c900f601e839880fb21bc447809b104901ae6d8828b0bba1c2a026ce5d044d00f601d8039009a0dac18e831b012e00f2026c0e1007200ec180836106c61a04265800b016e1224027816f007a0f6422181831c6603bc1b983e7009a0254068804b044d01366078c451d36312a01ec00b016e001c0468e6d012a01b45d7403b807203840278589001a002c0d5806b007a09b4040807d0076041c265844b01de15142a780830ca2054c2d28327060227cc1b083431bd602dc068804b009a089c02783ad090d021e41388a1013621c201dc06b007a021c065800701020e4403e80e1009e06ac01d859f0b36012426680ef0106170c32e8487044d00ee035803d010e032c03e80e1009e169404180ef0992) (ReplayFast.packedGroup 6 0x5362aa8f4a82970114661414787b2092203cc46d05d101560a5805503ee052c02a803f1996053466c805502963d3c1518163198101566558165028e059c66c814b00aa2d4403c8ed507e6122462d82931dde11cc856874a82cf05940a58147007b18ac2e58ed502da3dec57984a903f2059c0d3803c82db3b8c76a854d07563f4c2d0843f097e069c0b5c401071d059665581651995059e15c80bf131a07820b2c16703c6053466c807902ca33020b3c0790296077c15190af19810596237828b13861d5a053c0070b9618ac2c285a105be0b9430d86391d3d01de00982011f2601dc79583c7014e41220b1d06d00f1054e77390b2827b1c0c7384093807a0a5c83d40799982024c65580791996006e00d83ce80f3001c0498cab19aa04f462d8ff5196e07d47a78b510546162c2e78cd9051a01e2049ccd50126128c0a3c14719b5024e66a848516a2054c1458ed5199604f462d8157196e0e6c1cf809282af07a415586ee80f311d403c415399b20536357814b9fea32da0a3c58d19ad033e00380ce82833e540ad4069a006056200ac01500d104ee1d583c8826f15dc2be8481074e0e3c21d8ee4826b001c703412f87de1662096c0071c4504a62e28ed0824f034c84c835906e23baa092c0b507e2105c1b68fe507a2000c1cb8958824738d4030824b0162099c1bd411b9dc61d8c0e14105820a1cf477741159fc60a12089c591189d04462c88d60821b0fd41f580ee8213007c1414107979611bc5e24103851238fa065cd9b019504061d182e309ee0e6a07ec4151392059207dccf91956343407f8c6681f31d2426880ee81e303c42c8858f17e903c60788bd681e716445f840f18b1a2f4a072c46f0d6a1e72071c46f091e369a070c2ad0d99037e2398da68117022c1ed8f8b0e4e1db43cd80df0c4e0d5c16b86590bcd037e2f285e1061e1962045c6750cee178201cc02107b21b4471b80e504260e040ae80390172022a06ed04b060d03461ef8f0b0365033e0088e30819b086c3a640b780c202da023c0470896034a065c2831bd206ca063c02506e9031606380290189031e0638bfd00462c9a063c027004a031a04ac09503b5032600f8b16818f007c59f40c5804a008459640c3803e2b9a060c2af211502f62448eee810b30d417c80850e1902ce2c78d2e8153163c6b8409b8b1e323204ccd730b1a35c204bc58d188102563788dc31ddd02262c78d06810f0094348868b1d721d5435e8f2e810b364c81740838d5a1c42026c083009a3092041c233047234c2040d03f023501fe2e8867080fb2eb410d8c1a80f72554174406d85a205e201cc021007101ae16e82c480d30ea42b0406381aa018a028c56f00f5013e2b5836480930d0c0d140418aae2ac201ec62b0b9617cc191907a80772c3420282250522165c2d74039823e010201bc005079d00361448c1c800f001c070800d0a8a153c2c1400d807603f4003400b85f2373a003c0e1009e00dc1d1800d05be0124003808301de132c2d04007801a0dc40d68361048600dc16f80e1074600ec01c804f0016001c2d08107016e3e4c2bc4007801a00dc16f80e10746094401c800d06e206b41b08243001602bc01b82df05c2001c028804906d203841a6803d0746013c2d0810709960254077854500da0c04099818900d213ac043807d019e16ec44e4069835a2cdc2c78b2c8093003401b82df01c20e8c07c400d81c200dc1a683a30076013c0d6800d06c60b6416184ad093e03bc2e4816b0b5d0036024804f0b1200dc05f83410c961944036803d01c20e8c01d8039000e003429081730a0601ac2d7857b089a025c2d08dfb018610947c9404b851a0902006c04f001a001c005815100d2012a035c183045901a60ab811106d9012e6fa8226809300dc07083a30072013c2c4800d035a002c1af9085058612b4087849f094e03bc025831d065219440a8850500d20122025c1ad006e0d7c16180e1210a12b4027849f01de129c08783a30b12192432582fd0a0a012c034c44708860302025c1ad006e0b0c0709085095a013c24f80ef021e0e8c005804987a6041c22080c0807b03842c481ad035614bc16e853505ee0a6430b83230c9500de01d80e1000e002c01b854d007a012c044808d088201242128caf07aa0384027816f07da0d7c27680de8093038401b854d009e001c01d800b007a012c044844101de133c26681070aba04b4025804f01c200dc083854d000e00ec005803d0112110407784cf0aba133403580dd006e001c01d800b007a012c0448069007203842a6804f088203bc26784cd099202340838391035605bc7b280490ce201fc04084330526158a040c86910f220c445187ef11be238c185824f066e180c33b861280ff00340898825110e22443f280f10c3901ae025804f01c200dc083854d000e00ec005803d0112110407784cf0aba13341b08ff280d306b405582448097012c02780e1006e00f42a6803b035601a407784c9099e0332034c43f0b5d014e21f8424809700ec01e8ead0b6101262a68084807b038401b804f020e00e40068007001610ec1c28049007a05b420483cb0ac900f602480e1006e1534027843b01de133c2668107000e01fc0298ff3007206b4005836106e23f2c01e404981c200dc2a6804f087603bc26784c90356033201ec0e10a9a0fe479140378076)))) (q (q (ReplayFast.packedGroup 6 0x26c63941919f360644148422789ee1672110c2f91b29081e6c1858d1afd08166b5858d1add080e613811318310806622858d189107ee2c68b6883cf079c5c641ef8b1e2d6a0f6c28d19e5079e2c68b8883230b947ce829a80ef41840098077001d06261bf818882530ebc09440a783223a0a01ec03d014d07966ac85cb1ab5076e2398580839b2dcc2c68b768393014c77141c78b1a34d204bc0971879070669a81bf8b1a34c20d6cf151711069e2c68c6e834b163463e4149829234020ccc41b1dc9065e5cb818317d9001e0039064831f139c03f4147828e353a0c4c14508e2357a0bfc17f075601840c5811b09ea15940c48527071d001e0c5800683030a240c7416f8a4611fa0b1cf930816058a0b3c1351ae9051e2c68d5280f71a34383807b05d20bc4236820f028e3b1a0b1cd5d17b608d41ef821b0ae1052e17c813f8d1a002c3889028825f008c80a411380f2005600a81d7039e3aaa088c023166903be0ba8d4681c33f646ec8e1681170f7404540cf878a023e6d1838a80f305cc2c8858f1ac901360968079009a058c2e88112802300447c98485078e15344d74079809a009c0b9823300160442026c00d00f2013409a817301b2023c0118e9d073e0ed45988b2f16760eec59c408f82e6023a03ec019079d01e600680270d163704346871100f2033c03e407982e604d403c80270d1637040008da10d1a1c440708db50d92360a070cd4b1382356206cc3ab1d3901360b9804c819f3b6c3bd407d826a05cc2c78d571b021c746bf4079804e4052026c59118910056144816e801b04b4006903d1d4604b4006804d002a40ac0b3401580fa140c5548caf01b20384006807918760fbc21d841d01de005406740e1801a01f42818aa9195e036437b859102e62fc203ec04d033101e60068079025e04fc657850315520364070807d17fe275462540e1955232bc28180d90816019402280e0827f32bc2818aa9205a036606c8180825f01e4026812f17462fe410d89d5181d04be37b81a680f301e4082caa90ec6088203cc04d001a04140978079181904be006804d020a01e437b8bbc820b035c0a5407989fa17546c8400d801a40ac03c40c58ec606ea03cc00d034a3a8c082800d00be163c6678c0f20821b3c2c88078801b3a8c0068751025e0314554840b00ca140c09f80e0825f003409786b68323036c721412f838a091400680c51552140c657812f081604d40328451053a3a642418191004e08cc82081bf0d0e1d540ba8ddb08ae15940508489008a02ec2428b5e8323307c60e828d046a2812097c40b00ca305467b80db01c308cc0138dcf1c3e06fa062c1051dfe0036751800c80f305cc669807919cd003600680e1020a0664062819114321bd42c78bb4818b32bc1ec8aa900ca140c0e2841d027e04bc00a8191032e03140ae821b1e9906660d386f70331038600680e103270fc4657413f995e2aa420e813f087618d20c8ccaf15521074097813f0ec103860828fbc801b003420986f7032500360708105001a01940d681a6801b03840c88aa9195e140c20583d901b615940ba81bf143206fc10d858f001a11c471341bf804e08cc35541b1937639a20c8c105032106b62c78c0f004e040a070c0e10dee37720d3c58f177d06460c880270333163c60741918d2227ba082cea3020a01342c78c1d20e60be46e6413188da0ba42194105809a40da03cc079143d033e03e83cd1669023e3468707019e023c070c58f1865033e61b8f6918a5033601180271661013602681bb0ada017c08281c502661d8c7518191048a069406680c5019e04d42c78d750d92353a067c691026a1b3c070877c819b06ec3b180cf090a0ecc2678163134e0b1c101901907f2190c31f86470b620d540d4404d9d4601340668023004e38ea066cea3009a04d42c780cd18a21b2461940cd81c21b245ee80cd16fd0136751810504aa013401381350262064e2c78c3c8263009c09885d30de2163c5d7821b0ece06da098c0270ef901360828ea30d1a1a4439a8755038a04d4098804d03261b240f3419385062f9a098c1350e0e3a8c4e080e118a204c45d840e1826a05cc2c78d8b01c2358a0bbc28b031d04c610d89d8820b163c0968ea3189605cc6c380e11ab901fe0b98193033205dc02a810519661abc76a83ab025201fc0d3410582ee064c0cc80550d5e04c408281a784aa114476a83ab1dc612242bf840b1f0a13341c785a107b2078c75b8095034d041612a8c571962329c5a4848f055e0412098c19902ee1abc0c98451026e01fe12a81631daa1d8c77d83ab006e12ac09880ef069e198c200807f0b620e3c4d6851b0c9906ae10d81b6833305cc0cc419d847a3bd20ccc9f1033a066466940c985160322071c02101c5069e5ab802118bd068624780211c35067e664858d198906760ce81770d5e067c67389411991067e0bb858d033e2504662419f8d5e338a0cec1730325066e0ff81fa833316346674195855e009475c4193825a33842c68cdc831f008c4ab412384360f32053c2550756029a003c0070245062600381be80eb001c03a4187800e3cb20c2c0071b2d060e0038fd482ff001c6dc417d800e38d20bdc0071c9905e60038708801f001c007417799ca05ce0038dee82e3073c0eb86ee82df36740e68eb882cf163c66e416580060f3a0b1c0070b15) (q (ReplayFast.packedGroup 6 0x369c3c280a4824716341df804d16e6042601c800b05121e7c081c7550e860eac76a8ee30912102c74240f3878a11b41ec838e81bb11cc39b8eee8163059401b816d03fa07e4090815902b63ab4020c0410c9900e600a803880e711bc852403980e602c406e8039001503761df804d039902c60e080738016409c058807281a32eac060c21b029502c600583bf009a04b405885d705161e7c3aa8787200a01fc241829d08e63bbc2f284890c0a0e6c1d88971019232440318c408163059c2c681351aed01ce1df804d03cd013e11c810880730a2423880dd20021b044f18690801704b401c903d025a00e41df804d16c6002c0398037009e007c0108c1b02fe31a2027c12d007233bc0398ee3081600dc1d5800b1d6e0f641c78f8506f21abc2bf848102fe013a039c12d007233bc096803900e604b41df804d00722d8c35781310c5238da039cc6907e6074201cc0390182002c1df804d025a01cc058819702ee048c5f7803d01e502c60968bd104360efc0268b710206007c0108c2918ee01840c58289036e1bb46c98465041e08ac178824b015e3e5c20d82ee80e701f401cc0c1039e00e4039858f024602c2039c12d1a5e2f441ef821b01a23c1c01a802f00e500e600580c1039e060401c812d051234bc0db81b50de100e60968d2f051200e463b83bf009a04fc00f8c290ec6018c2579058827f086410a812d15b22b543458d9d1d7236bc0f5827b05ea34fc3c9858d0e2e0ad2060c0c100fa03bc096814e818304fc06041638b8e3c4a0a7cbed0b1a0de45f8413f827e0a240a78475006624320a7c14f030504fe0968d710b1a0de46b94039804200e2060c3bf009a04b40608b87079e006459080ef84363ba2060c3bf009a0a24774879f0426039439a878708ea0e2c2f383d9214502ce3888fc4813f007c04f80ef1ba1002e1df812d00fe058c0608cef025a0efc0268b63004602cc00540c1877e01fc0b180c1039e0be409f812d07562c346d98bd0839f0efc0268197825a044c5b840c1877e01fc0b1819705f2030409fc023027d030609683bf00fe058c17c819701820a2413d8711036b00cc0d8c46d05d241ba0cbc3bf009a04b477b418d8cc616c20b1c3bf00fe0134096816316c634540968a2d0b1a3a5c68c811918d1058e1df807f036a058c0c1c12d026a36120b1c1b5029f16341bc8129825a04d46c440e5825a04d45cc40758b1a313a012c18d002204a47da401184aa01dc008818d004a01d406d816280eb0634008812d20590096012818d00fe004403a80e502c6053c0898bc282c7044c67b40e580ea04b46a6816319f5004612a80770306063400880db02523482008c02500fe060c0c6801100ea03940cb4011804a01fc03a8183031a00440cbcd2101222f320c1c18d025a3494096818d030603946b0418d80ee016612a804d00b241ac0268059031a072c0268059031a065c6b78485076a12242578c8905563aac74881e31f4a35b20cbc59100b106360968d0d0b2235f424284af1396324a02cc025009a01540968059036206340cb41b180b200940268055025a060c0cbcd2d19da011403a8bcf043608a423889c4831b06340728d12831b409c0728d6e830717f40084059804a013402a812d1ad234dc6868d79025a011403a818300b2310a0c1c12d17d2086c76f87010dd62ae20a5ce8f0aa5013612a804c816708d468a404d80ee060c0a5804d016604b40228075002a024435b418380ee02cc096903d025a163c2c88d87076a0d6c14485f71935052e059811300ee0222059c129029601340b98183025a011403a809117ae121403b8489178204d45ea846f051602ca0c1c12d008a01d45e883df025a01dc09a8cef1a820a2c299414f87be06c2026c0250099052e0b981290381050e10d820e821f1abc5fb40e5890a260430a819a816304b45f6409187be1a9a03dc061025a28241ce80b1031a4192026c07700fd00ae0968d14804b095401580911f6a024401580e50266046464085fd009a352c012805918610096099812d004a38543aa8735138235640f2807a81cb00ac0488d5b00224172059ce470c0e0392048c02b012202cc0878591028601dc0158133025a0acc07d414380ee344a087c0910056043a059c0910056050c0598133005604b40fa81cf01f5050e69681f51a05024604882f90296075c0ea870e812301340a786b9032e02440968045035e00ac0ff8c2703062f3c10d8229028507fe09981cf8232004602c80108123065c01582b30122004482b4197809a03fc0158c750d5e325a0a7c02b1a5a04a602c83790021043e03b8d02816701dc676404d876a00ac0968d79212200ac0968d79073604b42c68981033618546be402b84aa3db4015804d025a357402c909480573db403b804d01660164096804500560f7c783810f0b1e073c0688d14821f04b40878cee8057060c015812d032e163c5e8410f87be086c784870713ed016624283b51f2601644c040b3825a35c44fa80b2818304b40548d2e809b01dc0264011825a12141da8f930e9e26040ff8eaf021e00447b8404d82e63e4c02684850956109409a8128809b04b43a7848509123db4099814f009a31dc6a185cd018234920f4c1e9060d05a60b4815880b307fc7578df500b108a61448cec83db0a240f640ab83ee1b5a01cc0391e0d016605580588137) (ReplayFast.packedGroup 6 0x11bc00f8f4881f7025407d801f0192040c0dd85750ada04542448de11c35040e3578ebb0de203fc5f9821b036639840f183d903be07740b184e481ff013c0b9858d021d03ee07c81bb1dce409c0f340f98d5e03e44a080c1163d03e65ce8b2304363f6c2c68b4507e62e82079c0c91af5039e05c80d281b302ec00f823b041a027410b835c81a71abc063c12d1daa3b8c09b8fae817b2df406d8b78816b00dc05140b1800a002420b8209083a18d407c862e81072e345c58b43169e031c0418ec8813f04b46238c391282310a049c12d170a2e3c4a08b92811f0f7c047853680af04b4007401d83160542007c1731d46024c0b9801d001e015c6f9804d01b63a8c01286af0312027c05a858d16fe2f741498e37070632141ec8167031e02c205ac00f003a015c0268df30d5e062404f80db1d4600945c18be1052638dc1c18c8707b2059c0c781da80af3a8c35790631282081a00ec173003a003c0268147006e00740bc8ea3004a0eac76a8ee302ca0364244807f02fe015c2bf80ad1f0a0e3c1ec8a0b0ac9027e7ee8d62803b05cc7519063013e00dc00e409f9d46081200ecea3004a003c357801d013e0a2c3cf8755017a3b5204fcd8317263c8464b401d9d4605fc03f8a2d1b860eac76a809f0235003e0b981491d46003c01280b51d1a01fc030863101b60dfc00c801d16ca3474790816718d5003e1bc81491d461abc0738e8d00fe009400780a3003200e40698b6481df036c05140e79d4602d2071c0191a39033e27a812102d102de00c8cfc816b006468740b183b6358a057c0191a29028e00c8d06801f03540078cfd1a3a31ac7908b648127028c04940a7827e33ea02bc0a70316015a053c1e1130a0d2c02bc061016e02bc02b81dc8147002c849409f8912115c236816a812740cc6bc4065844e167a00cc12d0032009400680651d460efc04a809319d2091467780ef047204d414e848303da281204ac19b090a1abc1d1898080cb095400cc0a700ca33ec5ae8c15003233dc00f86910eaa1cd409a89c119fd00660538065182a2d7400f8cfb04721a4434286870e861aa46c98edf0426006415e84112086329c11d80a107b202545e14093840600346094065814e0194058809303de002c1df814f0d221a2c34287350d7a1aa43b882bd082208e47808d95014601fc05084dd05e205d40aa815d0b1e027c07780e6812702c403280a7016a024c1bc81fa812708e420883bf00163a3403f801f1e02373c348868b0d0a137417886bd0d52028c0ba81550b1a024c0678f471a15024e0ae83f31dce428404984331e8e1dd463240b586f24222058c065014e02c40f7800b029e00e2058c065014e002c1df83ab1daa3b8c06c84890a9a04ec205807f039210946ef859b026e137431580b080cb038c05380651fee003405a800d195e04d46098b5b19d60f64679801f1d4d019607180a701e61abc032843301fe03ec5a48b2b010a2d9a07fccad1836021468b40fb81f6007c603858d01fd03ee34686911e8e28b465440f3983204fc5b0909f1a0501960328aa9081640ac00e81250c6208e460b40e3814e006205acc1316b6052c652401982ca0eac1cc83cf0816006405a8c1916c22f1c00f82390475029e0718fbb01c603ec05380f3077e01fc17c90050d261c4c7b4827b026a07b207dc13f001a33ba079cea31fed038e0538ea300fe038c67d8cf909ce03cc67b847112b503ce67d8ea300fe036467c40e39d4604fc053807f1d1a038c68180fb023241e2071cea3027e3a3476a84890d5e344461a8dbb1ddd029e00781730205003e0538cfb01e61abc67f806119ee036c007801d16ba059c1bc8c6301c63402079ccfb1d4633e45ae83ab006e3b54771817f0912102c631802101e5029e7518061027e04ac0538b5f008a18c400e86af07c22d7c238816706f22cf43518b68814f04cc09880a7008a047c77c86bd0d5e10cc4f38d0882630184007801d1d4604fc357813102e6059c0d38f211c6e0a3468f416782e61abc0c589790ec6020431b806305763dec25581a907ae0a7c0c6412b9d4604fc095803702fe2cf40b986af16d20f845b384730d4504ae01b8ea3027e059c0b986af0072034e010829d02f206641d58ed502fe0d9c2bf812b18da183c0698f8508e6254c016892a82cf3a8c0b9907882b311cc4f340ff982e308407f811917f5053e00f80231825052e00f8220827f002c6864125803a18c460b812396be2f14084c01f0475040e2c680f519e900461df801081df11c467540cf88e2342a05ac1251fca0bcc05a40b9824a3b52049caf3012502ce1ef80ce813f27846754095803202e4705404d822600d2020c02300731a440814035806a0efc026804116ee00e40b2803700163b8c1e780d90816006403f828917ae0254617817f18fa04d471b84731a91025675d80b3013d01060058039006a0efc06c807f012a030c1e7801907560e642058ed50912059401b812d1bbe137405882ed01de05fc1b3857f099a13241dc838f03fa15942d18121008103be5d980c118a9025601c83cf003200d41df804d01de2c9201ac1230072002c1df804d051204241d58ed51dc60f3c06c84890816006403f813505da0a74079813f06b200d404a413f806e0eac79080f3003e31ec0bf8c2c81e71a446d3874301e500d601a802f1251029600f8ebb1d72))) (q (q (ReplayFast.packedGroup 6 0x31d4388827b04f23d1c17c82a30d821a4402a80e9003e047404b80bc8197415463a40c78d161af475c8e4101d101c60fb8f4f00e23c92052c0c7026a0292064c017044a42da063c5d700130024061c1f7018303040ef408185920202060c00903ba0d24123821f07f902f60b989bc816f001411b40a5814a00243c640a5804e30b42db878d0e7230fc0968c4d00120fcc601807721562ce2051c1f31f3e06f204fc28d0149017602e8960813b04b46924099804e31ac68381d91a29022e15b808a812f03542704091804e0032046cd3f01b634c2045c2bb0345016e2c8805a80df044c013817301e9019e63c81730349017e096800b1a6d016e01380e2807b01fc013c135004d00ee0968d70804f00ec08581c50b22163c30f8ea300f205cc0b080f1136a2c54589828d00ee009c1198a2320e617dc6cf89911d722e7c342821d0e0e1aa417a82a501b100ee01e858f0076006c02d80971afe005c02f828d1b3e01540bd85f71929017e0968d591a9630c40618d5480b7006c01d803d025a016c008858f0b2201bc02f8c11013206441ec892080bf163c03380cd1aea0a34239893300021aec3b4805e80df005c0338d71013e000434686bb0ed2419c6c2828d08ea017e2f380fd01d5016e008858f0b22353c0c48b7f00463cd40008ec70e6a1e1c35d83890ace0e8402d869509c6022c6088d6680b730446b0403b8b1e00f400b803b00b604b40c2805f00de35aa02fcd4b01b6355202dc03b0b1e00f400b805b025a01bc6ba8d71013a01bc2c7828d199e17dc0bd8c8c80b7016c2c78017025a3e6c148822505ca0a6c190805f011a0f640c280bd00463c1c6a7403b807600f2037c0450309017e02d8a12807b00f4012858f0b22355c0348c111afe2fac02f801b1add01a60118b9080bf000435d868d0e221c1c14684751d4e3ac407581d300de083201ec0110b22163c60880c70036028c608858f0b22004405b80910b1e16446ba8b8d051a00f401180c100be17dc4c88eb919220bc40e9817d00d230f205bc011025a2e6c6b880b70251028e0968bf117ca2c940518bf6818f163c2c8812d17c235846b3801b028a42946a740c589ce36da061d041215102de1ef80231d4d02c60588e1680bf008c14680b713220bc400280030046000435d803d08e6017a060c0230d1a1c4461a8cce816f1a34388828d186a13040b98cd281631a240b740af8426029e13f81bc812f009404b40a39e6a42a204fc02702210276273867b20cd026601380231675025e01380231665024e1b480ce803b035400e4083825a029a026c1af0099015e02b8008808b04b4022400f801e0022027c04f010604b4004903a810700240418019803233c2041c083001a00646878233004e373c511868705e2084c39680e08107020c0968009048a00642198483053a346c67e828d04662812041c083001a41aa041c027007100f679a803c80eb04b4634407186ee0192034c4dd003e000435086850d5202ec084809d078205d4038815d02a9017e26e806880b3102c084403d8eaa3aca01ac01f0069002600480b70d5e002401e8379209d00f60968009007a010e1bc9092807b05cc01e800900860efc01280591ace354c0818b8280b304b402c801f1d761a443c287550e6a017c0c483e31b4d017e6a8829301b901661df802520a1010e01e83bf018d00f6004803d02e604b4849403d801200f4619858d02e630da01ec009007a355c2c681731ab500f60048173017202540a3803d0e0e010c76f858d0436359c5c18be108de007c02f8e0880872dfc0818d62807b174c75d8b80806b02ec0214009807a00d4004804f80323072004c6af001200dc0494035807a00240968035014e03bc01b803c806b002401b86af025a011402c81c5009e426c01a404f970a03246b64009825a01140588173012e04b40b980b1008a028c04c812d0012082420e840b0162011402780950d5e01d411c81bb0aea1abc0b980c5022a40ac24480832032007c3cb4075971203246ba404f825a1abc0588045009e025407c404f819203fc6ba403d825a013c03a803d0016310a01ec03d01a61abc60b8c1f08de174c388878506f20a347588ecd184100f601e86af01270714057809e807b031c01e804d040101d60278093025a312c0b980748127013c04980b90d5e305c60e8c1f08de174c516858d180e308404a83f3195e2cac5fd83d91e35024e04a804f01721abc04980c10376017c4b4879f13de3b9c04b40c1818603044a08bb1019600842c68c0307e63152061c0d1187d030659889411671024e61e894118a1013e073804f01261abc096800b00b22e3c07980a68127039c04986af009e016409680c1003e03ec0618e8d00fe01742198ea10d1a1a4426e8a950eaa0bc422b815b091205341ce40c38d22030a07dc01f0d22030c07d801f0d22030c68386911e0e3d1c1ef810681f7007c34882390822042409181071e8d030e68190a91a21030602c8b5f16c22d9c23785d31d1a42947a387850d820f8407580fd1e75024e073804f0d5e016406181c5012602be0b98034809f03ec027812d015d013e07d8095025a1abc08786af009e046c815812d01920304590411b8d5e013c09680c9010a2d4a027c12d1732007c1108cdf025a013c8158bee821f2e5c0648d8481f703ec04a86af0032341c68d8b650207) (ReplayFast.packedGroup 6 0x4150402583ba0a8c1158018803702ec00f839b073a0e7c20580d91bd2028200cceb90d1a09fc38381b903790056096800f04c60142004c0151d46002200ac12d002a00040078f4f03ee07741a482a3007e07d4052824706ce171c10f87631fa216740de839f1cd609fc2d982791d720f64388801f0e660e1c0f34009800200240968001001e396c00c8015046e005c7a781f703ba0d2401f801b000a1d8c02e81bd06120c8c18b81011ef60f5c2b5867101a6193200dc12d0002003c7ac80a30426006c64c8c9f1d1a318200dc12d0b1a326c62e80cb1929006609680150002003c11b80171e9e07dc0ee8349045600fc0fa80ed1eb20d9c05182471d46084c00c8f5303ce1abc04a858d16aa2e5c7468b9080330024000401586f20002005c6930e2608340578278800300340008015004e0064005837f08e23ccc8008711003609fc013858f00b600dc025401b8d82009c02783bf0016163c13c80e905460aac0eb811d13be00f404b8c6a802b005400640198032006c012802b209600ca015c0190036163c0138d0e803704b41bf858f004e072c02780991622016a00cc091025a3d9a000c12d001a16442c780270002002c015803b017235f4012807b12da2e3c0ab8c9280030064006858f004e006c687801b001a163c012806900021bac019c58f03d22e4200dc091001900660068113004e163c68380270022163c0208b64801b006c01980250072013400690a50032304409a8007019e3664024806f176d00660068039003601c2006c04d0072006400d803300be33ac14489330019017e00c805f182234d202fc019037d01360968019036100e60968023804605cc6a14023825a1e0a00dc12d00323a8c122801b1a7e045c2c681351a86033c83784830ba20a3430f80cc803704b400c8023003604d4834401b9d4602f400c802300e60a347fd8087003e3ccc80087110f0a1b04758827b0bca0564303832d098e01b200cc0b90066006c02f8025026a033c00c804d007225b4033807d1daa00842448b1b148228f47778dc30e0e1bc40d981ab028611941698303065e1c8a01ac1df03c6078411581091d1600d2039c135019d01c60198007026a01fc6cc80ce80df011405e4063847a08fc05f40618d1636bc5078dce80bb0adc15d80be809311cc5a58cb5013e32f2002c005010101160028186808707cc0684037825a054a00ec061003900a60138032800b00141e78173005201c40228451011a036c0e34029804e00dc03782ab008600a41448eb88087011406d80b4806f00dc0228451000a01e4021805c808b04b4024804500c634940138cfa808b012403980451a4901ce8168045808a01ca031c0450092018a039c1af001e018e0318037015101be03780d700ea00dc03980a900e601d4022858f13d901ce039806f01ae01d401b805d008a34ba03dc2891aa901d600283cf00de01d403d8027004a035406d807f0226340c0978b5e80f7024403ac07301b6008a039c00500de035c021406f806e01cc03780db008a3162037c07100e6036c0378067004e01d414481711b3d01ce04d8071800a04b4021406f825a320a031c0371a5d012605b800e808708dc0074023837e05cc69a400d80fe001e006804901c60034024802300de015c06481f702e61e240038aa9083e0302003c1f503ee010c6a98b791e9e03041518101000e398c1cb83b11eae018c63f40439356418c02180731acd010e2c680731ac5008e0068049004604b40214023801a012404e400d804e044c00680830226009c00680230b2200940b98b688047008c0378113004e0222011c0230d221d540008da10b22044c0138135138205cc68f405d9a4a036c690405183e20ff2024c17300ba0024096806f026a033c0d880710066009402680511a5e2db4675828d1c6e31cc06a8049017a007c06f8489018d01263b180d5026a0184003818b0836070c09384f50cc63ad470e85650b62137c024405180ba01bc0388025001200cc09681b10116001c20580b301e1001e096807b00a20e641ce844b000d022e019812d036202f4096808f214a03c2038c12d001201bc0d88caf1d460f6405e807107161cd40828e1500cd01c60048ea3017a04d4067806f1a6a0a340ca810518e50176004902b006605cc026812d00e201bc0d8813500ba017c049808b00cd024e67a81ed0d45022e3c0801880e340ac0128009025a01bc02280d51a5e2db46398f21213634d2004c12d001e022c05b812d001e3044357806f00ba07dc7a78009020201842468e5b0b3a3dec20485a70126028c0384095825a2e545928b9b00e62e82045c12d001e3044357808b014616c43328070811704b400786af03223044109821f0446022c7ad8f4f00123c9411b82a3020201841158e63008e01ec056814105e209f4105870c81170354040c12d001e088c04a808b03be07cc04040b181620ba2037c1930036015c0b9806f00660384026801b00ae01bc071c17305410386037801b01bb015c00c40d9803e3c42069c5b10b5a1114744408f9a5e2f440478d3e81a33dcc2ce40cf9a8a16340b98d48819b0a7450240cb93324012019cd23019a33b409a8d3b051600cc69680cf179e38fc82b802512da032a067c03300fa34b2066c033003634b2019cd2300660a3409a8d3a806704b469b802516de348c2388e370066)) (q (ReplayFast.packedGroup 4 0x8ac00a8f1f135500560048bb8801b004c15f800c802705cc035401183ee06f40058f25047e068a006c00920a5002e85a812d05c6398c0f982dd037a010c792839f0b4a08ac109820d0e0e1ccc004838908da17ec0c4400583ee00947a74003801e000400281f500062e1475180a50016001c5a7400b96f22e2404286af1715000e003800b0006352c02a82f900c2008464481190409000e75180a5003e042c0fa8003001a2f945ec8221000e2eea006cea3014a007c342869f0d0e376c00d84890f2e0032001c003046d00362448ea3014a00d4151820900660f5420e8239021a12740d6400b825a00246a64005801e000411b812d001a001c00b801303ee3c947a7822b026a0a8c24180150022001417c800b00322d3c7798cd10eaa115c7548489006200b41cd80471235001609a81f7001a0de400b8013000e2de45ec8cbf1aa6354427381a1018a31fc00280a6802308443878693200a32fa006c12d000e33340558d4c80030034000828e801b003c011800d0052009c3c480cf1d46009c8548077007100360078023000e009c2388011214a003465a8b6b179a277c00f806e807302f40008ebf16d5008e09680270045003e06e812d001e01e201bc61f1d46091c27f85c7043e17a40de40339d46082402c80a4801f003c000402b82e6) (ReplayFast.packedGroup 3 0x900f200ac02b81af01c20004006800b001e000c00285d70185001609681f5000e004405280050d5e357a008c2a3002204b45be813d01c900461cf839b0732153400880531fa1001e052800703ea11c4004801103ee0a44009801f16f62d3409c8b1c802704b4792822b03ee0a4479e821301620302008c1f71e4a0d2401b4005803e0012006c00f1e9e0002005c001001e000c7a7812d0022002c7928063052a07d4022827f033a03dc1908483001a004c792822b03ee0a8c15f801d00ca0d6400a80170012067a00bc12d1e3e06240af902512fe00bc48840159e4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25663 : (runProg 6 (evenMask 217) (s25663,get4 s25663 0) p25663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h50 h51 h57 h67 h74 h85 h89 h99 h116 h118 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s25663 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4130,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1031 116),Z5455,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u118 Z1967 118),(R Z7064 u119 119),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3005⟩,⟨⟨Z289,Z4410,Z289,Z289⟩,⟨Z1309,Z6159,Z1309,Z1309⟩,⟨(R Z2185 u74 74),(R Z7345 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z533 u9 9),Z4742,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6558,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u125 Z2340 125),(R Z7520 u89 89),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3517⟩,⟨⟨Z745,Z5083,Z745,Z745⟩,⟨Z1723,(R Z6836 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2483 112),(R Z7813 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4194,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u118 Z1137 118),Z5688,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2018,Z7093,Z2018,Z2018⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z323 u5 5),Z4482,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1359 u74 74),(R Z6306 u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u99 Z2226 99),(R Z7393 u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3372⟩,⟨⟨(R u10 Z568 10),Z4805,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1557 96),Z6724,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),(R Z7578 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5122,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1833,Z6881,Z1833,Z1833⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3877⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4258,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1195 u85 85),Z5979,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),Z7135,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u125 Z3141 125)⟩,⟨⟨Z379,Z4566,Z379,Z379⟩,⟨(R Z1407 u89 89),Z6389,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2255 48),(R Z7436 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3420⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4926,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6768 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z7615,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3668⟩,⟨⟨(R Z933 u114 114),Z5178,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1873,Z6946,Z1873,Z1873⟩,(R Z2865 u52 52),Z3998⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4322,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1221 32),(R Z6086 u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,Z7305,Z2121,Z2121⟩,(R u125 Z3191 125)⟩,⟨⟨(R u10 Z475 10),Z4666,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1445 96),Z6442,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2304,Z7472,Z2304,Z2304⟩,Z3462⟩,⟨⟨(R u10 Z678 10),Z5057,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1644 96),Z6798,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R Z7716 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3739⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5265,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1937,(R Z6990 u89 89),Z1937,Z1937⟩,(R (R Z2967 u50 50) u57 57),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5538,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1972,Z7069,Z1972,Z1972⟩,Z3009⟩,⟨⟨Z296,Z4426,Z296,Z296⟩,⟨(R u10 Z1315 10),Z6242,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2189,Z7354,Z2189,Z2189⟩,Z3322⟩,⟨⟨Z541,Z4754,Z541,Z541⟩,⟨(R u32 Z1523 32),Z6618,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z7528,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3525⟩,⟨⟨Z749,Z5094,Z749,Z749⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6844 u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2519 113),Z7830,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4210,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u85 85),Z5746,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2032 48),Z7100,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3078 u52 52)⟩,⟨⟨Z335,Z4498,Z335,Z335⟩,⟨Z1371,Z6324,Z1371,Z1371⟩,⟨(R u99 Z2232 99),Z7401,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3384⟩,⟨⟨Z590,Z4828,Z590,Z590⟩,⟨(R u96 Z1561 96),Z6733,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),(R Z7585 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5141,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1846 99),(R Z6890 u89 89),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u118 Z2780 118),Z3881⟩⟩,⟨⟨⟨Z184,Z4274,Z184,Z184⟩,⟨(R Z1199 u119 119),Z6002,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2073 112),Z7150,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u125 (R Z3152 u117 117) 125)⟩,⟨⟨Z389,Z4594,Z389,Z389⟩,⟨(R Z1412 u89 89),Z6394,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2269 112),(R Z7442 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3433⟩,⟨⟨Z651,Z4957,Z651,Z651⟩,⟨(R u96 Z1603 96),Z6779,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z7630,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3684⟩,⟨⟨(R u51 Z943 51),Z5186,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6955 u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u118 Z2882 118),Z4014⟩⟩,⟨⟨⟨Z261,Z4342,Z261,Z261⟩,⟨(R u96 Z1236 96),Z6111,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u97 97),Z7313,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R Z3233 u61 61)⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4690,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1452 96),(R Z6502 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2318 u61 61),(R Z7490 u89 89),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3467⟩,⟨⟨Z707,Z5063,Z707,Z707⟩,⟨(R u96 Z1648 96),Z6804,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),Z7741,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3760⟩,⟨⟨Z992,Z5277,Z992,Z992⟩,⟨Z1951,Z7009,Z1951,Z1951⟩,Z2976,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4162,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5568,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1993,Z7080,Z1993,Z1993⟩,Z3031⟩,⟨⟨Z300,Z4442,Z300,Z300⟩,⟨(R u10 Z1324 10),Z6266,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2212,Z7360,Z2212,Z2212⟩,Z3327⟩,⟨⟨Z557,Z4761,Z557,Z557⟩,⟨(R u32 Z1533 32),(R Z6692 u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),Z7543,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3560⟩,⟨⟨Z772,Z5104,Z772,Z772⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6859 u119 119),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u51 (R u49 Z2590 49) 51),Z3863⟩⟩,⟨⟨⟨Z149,Z4226,Z149,Z149⟩,⟨(R u21 Z1159 21),Z5923,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2041 48),(R Z7120 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z348 u67 67),Z4522,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1380,Z6342,Z1380,Z1380⟩,⟨Z2238,Z7408,Z2238,Z2238⟩,Z3393⟩,⟨⟨(R Z617 u74 74),Z4884,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z6738,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,(R Z7593 u119 119),Z2401,Z2401⟩,Z3637⟩,⟨⟨Z894,Z5146,Z894,Z894⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6898,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3885⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4290,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1206 32),Z6038,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,(R Z7167 u119 119),Z2083,Z2083⟩,(R u125 (R Z3157 u117 117) 125)⟩,⟨⟨Z404,Z4618,Z404,Z404⟩,⟨(R u32 Z1419 32),Z6410,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),Z7450,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3441⟩,⟨⟨Z665,Z4980,Z665,Z665⟩,⟨(R u96 Z1607 96),Z6785,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R Z7694 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3703⟩,⟨⟨Z953,Z5217,Z953,Z953⟩,⟨(R (R Z1918 u97 97) u117 117),Z6964,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u125 (R u113 Z2930 113) 125),Z4030⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4374,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z6120,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u10 Z2145 10),(R Z7321 u89 89),(R u10 Z2145 10),(R u10 Z2145 10)⟩,(R Z3262 u119 119)⟩,⟨⟨Z518,Z4718,Z518,Z518⟩,⟨Z1466,(R (R Z6519 u89 89) u119 119),Z1466,Z1466⟩,⟨(R u125 Z2329 125),(R Z7497 u119 119),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3495⟩,⟨⟨Z721,Z5067,Z721,Z721⟩,⟨(R u96 Z1652 96),Z6811,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),(R Z7750 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3764⟩,⟨⟨Z1016,Z5298,Z1016,Z1016⟩,⟨(R u118 Z1956 118),Z7020,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2991,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4178,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1100 21),Z5603,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2007,Z7087,Z2007,Z2007⟩,(R Z3046 u115 115)⟩,⟨⟨Z310,Z4458,Z310,Z310⟩,⟨(R Z1355 u89 89),Z6285,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2219,Z7375,Z2219,Z2219⟩,Z3337⟩,⟨⟨(R Z563 u67 67),Z4779,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z6717,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z7550,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3579⟩,⟨⟨Z777,Z5110,Z777,Z777⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6866,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,(R u116 Z2674 116),Z3873⟩⟩,⟨⟨⟨Z159,Z4242,Z159,Z159⟩,⟨(R u21 Z1164 21),Z5966,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2050 48),Z7129,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 Z3132 125)⟩,⟨⟨Z353,Z4542,Z353,Z353⟩,⟨Z1395,Z6364,Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R Z7419 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3399⟩,⟨⟨Z628,Z4910,Z628,Z628⟩,⟨(R u32 Z1579 32),Z6745,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),(R Z7608 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3658⟩,⟨⟨Z920,Z5158,Z920,Z920⟩,⟨(R u116 Z1858 116),(R Z6935 u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2797,Z3982⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4306,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1215 32),Z6062,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7296 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4646,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1430 32),Z6423,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),Z7465,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3452⟩,⟨⟨Z669,Z5005,Z669,Z669⟩,⟨(R u32 Z1633 32),Z6791,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2453,(R Z7709 u89 89),Z2453,Z2453⟩,Z3719⟩,⟨⟨(R Z957 u17 17),Z5241,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1924,(R Z6982 u89 89),Z1924,Z1924⟩,Z2958,Z4046⟩⟩,⟨⟨⟨Z277,Z4394,Z277,Z277⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6138,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2176,(R Z7328 u119 119),Z2176,Z2176⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z529,Z4733,Z529,Z529⟩,⟨(R u21 Z1483 21),(R Z6524 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u125 Z2335 125),(R Z7514 u89 89),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3510⟩,⟨⟨Z736,Z5071,Z736,Z736⟩,⟨(R u96 Z1656 96),(R Z6829 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),(R Z7799 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3829⟩,⟨⟨(R u116 Z1022 116),Z5306,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u118 Z1960 118),Z7053,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2997 u114 114),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4134,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1035 116),Z5473,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1968,Z7065,Z1968,Z1968⟩,Z3006⟩,⟨⟨Z292,Z4414,Z292,Z292⟩,⟨(R u10 Z1310 10),Z6162,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R Z2186 u74 74),(R Z7346 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3317⟩,⟨⟨(R Z534 u9 9),Z4744,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1520 32),Z6560,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u125 Z2341 125),Z7523,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3521⟩,⟨⟨Z746,Z5089,Z746,Z746⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6837 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),Z7815,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4198,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u118 Z1139 118),Z5720,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u99 Z2021 99),(R Z7096 u89 89),(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z3052⟩,⟨⟨(R Z326 u5 5),Z4486,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1360,Z6310,Z1360,Z1360⟩,⟨(R u99 Z2229 99),Z7395,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3375⟩,⟨⟨(R u10 Z569 10),Z4808,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1558 96),Z6728,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),(R Z7580 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5133,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6886,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,(R u118 Z2774 118),Z3878⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4262,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5986 u89 89),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2067 112),Z7145,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u125 Z3143 125)⟩,⟨⟨Z380,Z4578,Z380,Z380⟩,⟨(R Z1408 u89 89),Z6390,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2259 48),(R Z7437 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3424⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4930,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z6769,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),Z7616,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3670⟩,⟨⟨(R Z934 u114 114),Z5183,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6948 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R (R Z2866 u52 52) u54 54),Z4002⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4330,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z6090,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2125,(R Z7309 u89 89),Z2125,Z2125⟩,(R u125 (R u118 Z3192 118) 125)⟩,⟨⟨(R u10 Z478 10),Z4670,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1446 96),Z6444,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,(R Z7483 u119 119),Z2306,Z2306⟩,Z3463⟩,⟨⟨Z680,Z5058,Z680,Z680⟩,⟨(R u96 Z1645 96),Z6799,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R (R Z7727 u89 89) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3756⟩,⟨⟨Z989,Z5266,Z989,Z989⟩,⟨Z1942,Z6994,Z1942,Z1942⟩,(R (R Z2968 u50 50) u57 57),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5541,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1977,(R Z7071 u89 89),Z1977,Z1977⟩,Z3018⟩,⟨⟨Z297,Z4430,Z297,Z297⟩,⟨Z1316,(R Z6250 u89 89),Z1316,Z1316⟩,⟨Z2193,Z7355,Z2193,Z2193⟩,Z3323⟩,⟨⟨Z542,Z4755,Z542,Z542⟩,⟨(R u32 Z1530 32),(R Z6638 u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),Z7529,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3553⟩,⟨⟨Z761,Z5095,Z761,Z761⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6845,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z7849 u119 119),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨Z1148,Z5875,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R Z7103 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u116 Z3080 116)⟩,⟨⟨Z336,Z4502,Z336,Z336⟩,⟨Z1374,(R Z6334 u119 119),Z1374,Z1374⟩,⟨(R u99 Z2233 99),Z7403,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3385⟩,⟨⟨(R Z613 u74 74),Z4831,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1572,Z6734,Z1572,Z1572⟩,⟨(R u112 Z2389 112),(R Z7586 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5143,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6891,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3882⟩⟩,⟨⟨⟨Z185,Z4278,Z185,Z185⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z6014 u119 119),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2074 112),(R Z7154 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u125 (R Z3153 u117 117) 125)⟩,⟨⟨Z392,Z4602,Z392,Z392⟩,⟨Z1413,(R Z6405 u89 89),Z1413,Z1413⟩,⟨(R u112 Z2273 112),Z7445,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3434⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨(R u96 Z1604 96),Z6780,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),(R Z7689 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3697⟩,⟨⟨Z944,Z5203,Z944,Z944⟩,⟨Z1899,Z6956,Z1899,Z1899⟩,(R u113 Z2921 113),Z4018⟩⟩,⟨⟨⟨Z262,Z4354,Z262,Z262⟩,⟨(R u96 Z1238 96),Z6114,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u97 97),(R Z7316 u119 119),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4698,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1456 96),(R Z6506 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2319 u61 61),Z7491,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3488⟩,⟨⟨Z717,Z5064,Z717,Z717⟩,⟨(R u96 Z1649 96),(R Z6807 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),(R Z7744 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3761⟩,⟨⟨Z1003,Z5280,Z1003,Z1003⟩,⟨(R u118 Z1953 118),(R Z7012 u119 119),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2984,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4166,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5571,Z1095,Z1095⟩,⟨Z1997,Z7082,Z1997,Z1997⟩,Z3032⟩,⟨⟨Z305,Z4446,Z305,Z305⟩,⟨(R u10 Z1327 10),(R Z6278 u119 119),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2214 u35 35),Z7370,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3328⟩,⟨⟨(R Z559 u67 67),Z4763,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6693 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),Z7544,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3561⟩,⟨⟨Z773,Z5106,Z773,Z773⟩,⟨(R (R Z1762 u97 97) u114 114),Z6860,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R u116 Z2671 116),Z3864⟩⟩,⟨⟨⟨Z150,Z4230,Z150,Z150⟩,⟨(R u21 Z1160 21),Z5954,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2045 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z349 u67 67),Z4526,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1381,Z6350,Z1381,Z1381⟩,⟨Z2242,Z7409,Z2242,Z2242⟩,Z3394⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨(R u32 Z1576 32),Z6740,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),Z7594,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3639⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5147,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1853 99),Z6899,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u118 (R Z2786 u114 114) 118),Z3886⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4294,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1209 32),Z6042,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,(R Z7168 u119 119),Z2084,Z2084⟩,Z3158⟩,⟨⟨Z405,Z4626,Z405,Z405⟩,⟨(R u32 Z1424 32),Z6418,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2280 112),Z7451,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3445⟩,⟨⟨Z666,Z4984,Z666,Z666⟩,⟨(R u96 Z1608 96),Z6786,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),(R Z7695 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3704⟩,⟨⟨(R u51 Z954 51),Z5235,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6967 u119 119),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u113 Z2933 113),Z4034⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4378,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),(R Z6126 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u10 Z2146 10),Z7322,(R u10 Z2146 10),(R u10 Z2146 10)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z519,Z4722,Z519,Z519⟩,⟨(R u21 Z1474 21),(R (R Z6520 u89 89) u119 119),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2330,Z7498,Z2330,Z2330⟩,Z3496⟩,⟨⟨(R Z723 u74 74),Z5068,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6814 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),Z7752,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3823⟩,⟨⟨Z1017,Z5303,Z1017,Z1017⟩,⟨Z1957,(R Z7031 u119 119),Z1957,Z1957⟩,(R Z2993 u114 114),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4182,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1101 21),Z5618,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u99 Z2010 99),Z7088,(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R Z3047 u115 115)⟩,⟨⟨Z320,Z4462,Z320,Z320⟩,⟨(R (R Z1356 u74 74) u89 89),Z6286,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u99 Z2223 99),(R Z7379 u119 119),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3339⟩,⟨⟨(R Z564 u67 67),Z4792,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),Z6718,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R Z7561 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5116,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6867,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3874⟩⟩,⟨⟨⟨Z160,Z4246,Z160,Z160⟩,⟨Z1167,Z5974,Z1167,Z1167⟩,⟨(R u112 Z2058 112),Z7130,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u125 Z3134 125)⟩,⟨⟨Z354,Z4550,Z354,Z354⟩,⟨Z1403,Z6370,Z1403,Z1403⟩,⟨(R u48 Z2249 48),Z7420,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3412⟩,⟨⟨Z634,Z4912,Z634,Z634⟩,⟨(R u32 Z1580 32),Z6746,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),Z7609,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3661⟩,⟨⟨Z921,Z5160,Z921,Z921⟩,⟨(R u116 Z1860 116),Z6936,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u51 Z2805 51),Z3986⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4310,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),Z6070,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7299,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4650,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1432 32),(R Z6433 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),Z7466,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3455⟩,⟨⟨Z670,Z5007,Z670,Z670⟩,⟨(R u32 Z1636 32),Z6793,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R Z7710 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3733⟩,⟨⟨Z967,Z5242,Z967,Z967⟩,⟨Z1925,(R Z6985 u89 89),Z1925,Z1925⟩,Z2959,Z4050⟩⟩,⟨⟨⟨Z283,Z4398,Z283,Z283⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6142,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2179,Z7329,Z2179,Z2179⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z530,Z4734,Z530,Z530⟩,⟨(R Z1489 u61 61),(R Z6525 u89 89),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u125 Z2337 125),(R Z7515 u89 89),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3512⟩,⟨⟨Z737,Z5072,Z737,Z737⟩,⟨(R u96 Z1657 96),(R Z6831 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),Z7800,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3830⟩,⟨⟨Z1023,Z5416,Z1023,Z1023⟩,⟨(R u118 Z1962 118),Z7054,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z2998 u114 114),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z5514,Z1036,Z1036⟩,⟨(R u118 Z1969 118),Z7066,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u51 Z3007 51)⟩,⟨⟨Z294,Z4418,Z294,Z294⟩,⟨Z1312,Z6234,Z1312,Z1312⟩,⟨(R Z2187 u74 74),(R (R Z7349 u89 89) u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3319⟩,⟨⟨(R Z536 u9 9),Z4746,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1521 32),Z6562,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,Z7524,Z2343,Z2343⟩,Z3522⟩,⟨⟨Z747,Z5091,Z747,Z747⟩,⟨(R (R Z1734 u2 2) u33 33),Z6840,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2485 112),(R Z7827 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4202,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u118 Z1140 118),Z5744,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2027 u119 119),Z7097,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3075⟩,⟨⟨Z329,Z4490,Z329,Z329⟩,⟨Z1362,Z6318,Z1362,Z1362⟩,⟨(R u99 Z2230 99),Z7398,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3378⟩,⟨⟨(R u10 Z579 10),Z4817,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u96 Z1559 96),Z6729,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R Z7581 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5138,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1844 u52 52),Z6887,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u118 Z2775 118),Z3879⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4266,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5990,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),(R Z7148 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u125 Z3147 125)⟩,⟨⟨Z383,Z4582,Z383,Z383⟩,⟨(R Z1409 u89 89),Z6391,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z7440 u89 89) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3427⟩,⟨⟨Z647,Z4932,Z647,Z647⟩,⟨(R u96 Z1601 96),Z6776,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),(R Z7627 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3672⟩,⟨⟨Z936,Z5184,Z936,Z936⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6949,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u118 (R u116 Z2878 116) 118),Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4334,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1232 96),Z6106,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2128,Z7310,Z2128,Z2128⟩,(R u125 (R u118 Z3193 118) 125)⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4682,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1450 96),(R Z6494 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2310,(R Z7484 u119 119),Z2310,Z2310⟩,Z3464⟩,⟨⟨Z695,Z5060,Z695,Z695⟩,⟨(R u96 Z1646 96),(R Z6802 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),(R (R Z7728 u89 89) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3758⟩,⟨⟨Z990,Z5267,Z990,Z990⟩,⟨(R Z1948 u54 54),(R Z6997 u119 119),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R Z2970 u50 50) u57 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5559,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1981,Z7075,Z1981,Z1981⟩,Z3026⟩,⟨⟨Z298,Z4434,Z298,Z298⟩,⟨(R u10 Z1317 10),Z6254,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2202,(R Z7358 u119 119),Z2202,Z2202⟩,Z3325⟩,⟨⟨Z545,Z4757,Z545,Z545⟩,⟨(R u32 Z1531 32),Z6644,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z7539,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3557⟩,⟨⟨Z765,Z5097,Z765,Z765⟩,⟨Z1749,Z6846,Z1749,Z1749⟩,(R u51 (R u49 Z2586 49) 51),Z3860⟩⟩,⟨⟨⟨Z146,Z4218,Z146,Z146⟩,⟨(R u21 Z1149 21),Z5879,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2038 48),Z7104,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u116 Z3086 116)⟩,⟨⟨Z346,Z4510,Z346,Z346⟩,⟨Z1375,Z6338,Z1375,Z1375⟩,⟨Z2234,Z7404,Z2234,Z2234⟩,Z3388⟩,⟨⟨(R Z614 u74 74),Z4832,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1573 32),Z6735,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),Z7589,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5144,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 Z1848 99),Z6894,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3883⟩⟩,⟨⟨⟨Z186,Z4282,Z186,Z186⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R u112 Z2076 112),Z7155,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z401,Z4610,Z401,Z401⟩,⟨(R u32 Z1414 32),(R Z6406 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),Z7446,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3436⟩,⟨⟨Z660,Z4970,Z660,Z660⟩,⟨(R u96 Z1605 96),(R Z6782 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),(R Z7690 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3699⟩,⟨⟨(R u51 Z945 51),Z5211,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1901,(R Z6960 u89 89),Z1901,Z1901⟩,(R u125 (R u113 Z2924 113) 125),Z4022⟩⟩,⟨⟨⟨Z263,Z4366,Z263,Z263⟩,⟨(R u96 Z1241 96),Z6115,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z7317,Z2136,Z2136⟩,(R Z3235 u61 61)⟩,⟨⟨Z512,Z4702,Z512,Z512⟩,⟨(R u96 Z1457 96),(R Z6508 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u125 Z2327 125),Z7493,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3491⟩,⟨⟨(R Z719 u74 74),Z5065,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1650 96),Z6808,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),Z7745,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3762⟩,⟨⟨(R Z1014 u52 52),Z5287,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1954,(R Z7018 u119 119),Z1954,Z1954⟩,Z2985,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4170,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1096 21),Z5592,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1999 u35 35),(R Z7084 u89 89),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z3035⟩,⟨⟨Z308,Z4450,Z308,Z308⟩,⟨Z1351,(R Z6280 u119 119),Z1351,Z1351⟩,⟨(R u99 Z2217 99),(R Z7373 u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3333⟩,⟨⟨(R Z560 u67 67),Z4769,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),(R Z6695 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R Z7548 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3572⟩,⟨⟨Z774,Z5107,Z774,Z774⟩,⟨(R (R Z1763 u97 97) u114 114),Z6861,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R u116 Z2672 116),Z3866⟩⟩,⟨⟨⟨Z151,Z4234,Z151,Z151⟩,⟨(R u21 Z1161 21),Z5955,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2047 48),(R Z7125 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u116 Z3098 116)⟩,⟨⟨(R Z351 u67 67),Z4530,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1385,(R Z6358 u89 89),Z1385,Z1385⟩,⟨(R u48 Z2243 48),(R Z7412 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3395⟩,⟨⟨Z621,Z4906,Z621,Z621⟩,⟨(R u32 Z1577 32),Z6741,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),Z7595,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3641⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5152,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z6928 u119 119),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,Z2795,Z3974⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4298,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1210 32),Z6050,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7170,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4634,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1425 32),Z6421,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),Z7461,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3446⟩,⟨⟨Z667,Z4985,Z667,Z667⟩,⟨Z1624,(R Z6789 u119 119),Z1624,Z1624⟩,⟨(R u112 Z2436 112),(R Z7705 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3706⟩,⟨⟨(R u51 Z955 51),Z5236,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6968,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u125 (R u113 Z2936 113) 125),Z4038⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4382,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),(R Z6127 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u10 Z2156 10),Z7324,(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z520,Z4726,Z520,Z520⟩,⟨(R u21 Z1477 21),(R Z6521 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u125 Z2331 125),Z7499,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3500⟩,⟨⟨Z724,Z5069,Z724,Z724⟩,⟨(R u96 Z1654 96),Z6815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),(R Z7763 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3826⟩,⟨⟨Z1018,Z5304,Z1018,Z1018⟩,⟨(R u118 Z1958 118),(R Z7032 u119 119),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z2994 u114 114),Z4106⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4186,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u21 Z1103 21),Z5635,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u99 Z2014 99),(R Z7091 u119 119),(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R Z3049 u115 115)⟩,⟨⟨(R Z321 u5 5),Z4466,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6287,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u99 Z2224 99),Z7380,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3351⟩,⟨⟨Z565,Z4799,Z565,Z565⟩,⟨(R u96 Z1549 96),(R Z6720 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R Z7562 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5117,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6878 u119 119),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3875⟩⟩,⟨⟨⟨Z161,Z4250,Z161,Z161⟩,⟨Z1180,Z5977,Z1180,Z1180⟩,⟨(R u112 Z2061 112),(R Z7133 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u125 Z3135 125)⟩,⟨⟨Z377,Z4554,Z377,Z377⟩,⟨Z1404,(R Z6386 u119 119),Z1404,Z1404⟩,⟨(R u48 Z2253 48),Z7421,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3417⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4916,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z6765,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z7610,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3665⟩,⟨⟨(R Z931 u114 114),Z5167,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u116 Z1863 116),Z6939,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u51 Z2806 51),Z3990⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4314,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1218 32),Z6074,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R Z7303 u119 119),Z2110,Z2110⟩,(R u125 (R u118 Z3189 118) 125)⟩,⟨⟨(R u10 Z471 10),Z4654,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1440 96),(R Z6434 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R Z7470 u119 119),Z2295,Z2295⟩,Z3456⟩,⟨⟨Z671,Z5022,Z671,Z671⟩,⟨(R u32 Z1642 32),(R Z6795 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R (R Z7714 u89 89) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3735⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5253,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1929,(R (R Z6988 u89 89) u119 119),Z1929,Z1929⟩,Z2962,Z4054⟩⟩,⟨⟨⟨Z287,Z4402,Z287,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6154 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2183,Z7330,Z2183,Z2183⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z531,Z4736,Z531,Z531⟩,⟨(R u125 Z1502 125),Z6538,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u125 Z2338 125),(R (R Z7518 u89 89) u119 119),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3514⟩,⟨⟨Z738,Z5077,Z738,Z738⟩,⟨(R u96 Z1658 96),(R Z6832 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z7801,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3831⟩,⟨⟨(R u116 Z1024 116),Z5422,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1963,Z7055,Z1963,Z1963⟩,Z2999,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1044 21),Z5534,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u118 Z1970 118),Z7068,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u51 Z3008 51)⟩,⟨⟨Z295,Z4422,Z295,Z295⟩,⟨(R u10 Z1313 10),Z6238,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R Z2188 u74 74),(R Z7351 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3321⟩,⟨⟨(R Z538 u9 9),Z4751,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1522 32),Z6602,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,(R Z7527 u119 119),Z2348,Z2348⟩,Z3524⟩,⟨⟨Z748,Z5093,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6841,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R Z7828 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u118 Z1141 118),Z5745,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2030,Z7099,Z2030,Z2030⟩,(R Z3077 u52 52)⟩,⟨⟨Z330,Z4494,Z330,Z330⟩,⟨Z1368,Z6322,Z1368,Z1368⟩,⟨Z2231,(R Z7400 u89 89),Z2231,Z2231⟩,Z3380⟩,⟨⟨(R u10 Z580 10),Z4819,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u96 Z1560 96),Z6732,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R (R Z7584 u89 89) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5139,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 Z1845 99),Z6888,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u118 Z2776 118),Z3880⟩⟩,⟨⟨⟨Z180,Z4270,Z180,Z180⟩,⟨(R (R Z1198 u85 85) u119 119),Z5998,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2071 112),Z7149,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u125 Z3150 125)⟩,⟨⟨Z386,Z4586,Z386,Z386⟩,⟨(R Z1410 u89 89),Z6393,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2261 48),(R Z7441 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3432⟩,⟨⟨Z648,Z4953,Z648,Z648⟩,⟨(R u96 Z1602 96),Z6777,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),(R Z7628 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3675⟩,⟨⟨Z941,Z5185,Z941,Z941⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6951,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u118 (R u116 Z2879 116) 118),Z4010⟩⟩,⟨⟨⟨Z247,Z4338,Z247,Z247⟩,⟨(R u96 Z1235 96),Z6110,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u97 97),Z7312,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4686,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1451 96),(R Z6496 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,Z7486,Z2313,Z2313⟩,Z3465⟩,⟨⟨Z706,Z5062,Z706,Z706⟩,⟨(R u96 Z1647 96),Z6803,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),(R Z7730 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3759⟩,⟨⟨Z991,Z5272,Z991,Z991⟩,⟨(R Z1950 u54 54),Z6998,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R Z2971 u50 50) u57 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4158,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5567,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1992,(R Z7078 u119 119),Z1992,Z1992⟩,Z3028⟩,⟨⟨Z299,Z4438,Z299,Z299⟩,⟨(R u10 Z1321 10),Z6262,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2205,Z7359,Z2205,Z2205⟩,Z3326⟩,⟨⟨Z548,Z4760,Z548,Z548⟩,⟨(R u32 Z1532 32),Z6646,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),(R Z7542 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3559⟩,⟨⟨Z768,Z5100,Z768,Z768⟩,⟨(R (R Z1759 u97 97) u114 114),Z6856,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u51 (R u49 Z2588 49) 51),Z3861⟩⟩,⟨⟨⟨Z147,Z4222,Z147,Z147⟩,⟨(R u21 Z1151 21),Z5883,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2039 48),Z7105,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u116 Z3087 116)⟩,⟨⟨(R Z347 u67 67),Z4518,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1376,Z6340,Z1376,Z1376⟩,⟨(R u99 Z2235 99),(R Z7407 u119 119),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3392⟩,⟨⟨Z616,Z4868,Z616,Z616⟩,⟨(R u32 Z1574 32),(R Z6737 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2399,Z7590,Z2399,Z2399⟩,Z3635⟩,⟨⟨Z883,Z5145,Z883,Z883⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6897 u119 119),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3884⟩⟩,⟨⟨⟨Z187,Z4286,Z187,Z187⟩,⟨(R u32 Z1203 32),Z6030,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2079,Z7156,Z2079,Z2079⟩,(R u125 (R Z3156 u117 117) 125)⟩,⟨⟨Z403,Z4614,Z403,Z403⟩,⟨(R u32 Z1418 32),(R Z6407 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),(R Z7449 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3437⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R u96 Z1606 96),Z6783,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),(R (R Z7693 u89 89) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3701⟩,⟨⟨(R u51 Z946 51),Z5213,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1906,Z6963,Z1906,Z1906⟩,(R u113 Z2927 113),Z4026⟩⟩,⟨⟨⟨Z267,Z4370,Z267,Z267⟩,⟨(R u96 Z1242 96),Z6118,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,Z7318,Z2144,Z2144⟩,Z3236⟩,⟨⟨Z517,Z4706,Z517,Z517⟩,⟨(R u96 Z1458 96),(R (R Z6517 u89 89) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2328,Z7494,Z2328,Z2328⟩,Z3493⟩,⟨⟨(R Z720 u74 74),Z5066,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1651 96),Z6810,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2474 112),Z7746,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3763⟩,⟨⟨(R Z1015 u52 52),Z5293,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1955,Z7019,Z1955,Z1955⟩,Z2988,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4174,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1098 21),Z5601,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u99 Z2004 99),Z7085,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3044⟩,⟨⟨Z309,Z4454,Z309,Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z6282,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2218,Z7374,Z2218,Z2218⟩,Z3335⟩,⟨⟨(R Z562 u67 67),Z4775,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),(R Z6696 u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),Z7549,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3575⟩,⟨⟨Z775,Z5108,Z775,Z775⟩,⟨(R u99 Z1796 99),(R Z6865 u119 119),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u116 Z2673 116),Z3868⟩⟩,⟨⟨⟨Z158,Z4238,Z158,Z158⟩,⟨(R u21 Z1162 21),Z5958,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2048 48),(R Z7126 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3101⟩,⟨⟨(R Z352 u67 67),Z4538,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1394,Z6362,Z1394,Z1394⟩,⟨(R u48 Z2247 48),Z7415,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3397⟩,⟨⟨Z622,Z4908,Z622,Z622⟩,⟨(R u32 Z1578 32),(R Z6744 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z7605,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3654⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5157,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1856 116),Z6933,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2796,Z3978⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4302,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1212 32),(R Z6058 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7293,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4642,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1426 32),Z6422,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2285 112),(R Z7464 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3449⟩,⟨⟨Z668,Z4986,Z668,Z668⟩,⟨(R u32 Z1632 32),Z6790,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2437 112),(R (R Z7708 u89 89) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3716⟩,⟨⟨(R u51 Z956 51),Z5240,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6969,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2946,Z4042⟩⟩,⟨⟨⟨Z276,Z4390,Z276,Z276⟩,⟨Z1255,Z6130,Z1255,Z1255⟩,⟨Z2168,Z7325,Z2168,Z2168⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z522,Z4730,Z522,Z522⟩,⟨(R u21 Z1480 21),(R Z6522 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u125 Z2333 125),(R Z7512 u89 89),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3505⟩,⟨⟨Z735,Z5070,Z735,Z735⟩,⟨(R u96 Z1655 96),Z6816,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),Z7766,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3828⟩,⟨⟨(R u116 Z1019 116),Z5305,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1959,Z7034,Z1959,Z1959⟩,(R Z2996 u114 114),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4190,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 Z1134 118),Z5680,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u99 Z2016 99),Z7092,(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R Z3050 u115 115)⟩,⟨⟨(R Z322 u5 5),Z4470,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6298,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2225,Z7381,Z2225,Z2225⟩,Z3352⟩,⟨⟨(R u10 Z567 10),Z4804,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1556 96),Z6721,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z7564,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5120,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R Z6879 u119 119),Z1818,Z1818⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3876⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4254,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1191,Z5978,Z1191,Z1191⟩,⟨(R u112 Z2064 112),Z7134,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u125 Z3137 125)⟩,⟨⟨Z378,Z4562,Z378,Z378⟩,⟨Z1406,(R Z6388 u119 119),Z1406,Z1406⟩,⟨(R u48 Z2254 48),(R Z7434 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3418⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4924,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z6766,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),(R Z7614 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3666⟩,⟨⟨(R Z932 u114 114),Z5173,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1871,(R Z6942 u119 119),Z1871,Z1871⟩,Z2807,Z3994⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1219 32),Z6076,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2116,Z7304,Z2116,Z2116⟩,(R u125 Z3190 125)⟩,⟨⟨(R u10 Z472 10),Z4662,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1444 96),(R Z6436 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2302,Z7471,Z2302,Z2302⟩,Z3460⟩,⟨⟨(R u10 Z676 10),Z5037,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1643 96),Z6796,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z7715 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3737⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5261,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1931,(R Z6989 u89 89),Z1931,Z1931⟩,Z2965,Z4058⟩⟩,⟨⟨⟨Z288,Z4406,Z288,Z288⟩,⟨Z1307,Z6158,Z1307,Z1307⟩,⟨(R Z2184 u74 74),(R Z7343 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z532,Z4738,Z532,Z532⟩,⟨(R u125 Z1508 125),Z6542,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2339,(R Z7519 u89 89),Z2339,Z2339⟩,Z3515⟩,⟨⟨Z739,Z5081,Z739,Z739⟩,⟨Z1712,(R (R Z6835 u89 89) u119 119),Z1712,Z1712⟩,⟨(R u112 Z2482 112),(R Z7812 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3832⟩,⟨⟨(R u116 Z1025 116),Z5436,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u118 Z1966 118),Z7061,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u51 Z3004 51),Z4126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25663 ok25663)
