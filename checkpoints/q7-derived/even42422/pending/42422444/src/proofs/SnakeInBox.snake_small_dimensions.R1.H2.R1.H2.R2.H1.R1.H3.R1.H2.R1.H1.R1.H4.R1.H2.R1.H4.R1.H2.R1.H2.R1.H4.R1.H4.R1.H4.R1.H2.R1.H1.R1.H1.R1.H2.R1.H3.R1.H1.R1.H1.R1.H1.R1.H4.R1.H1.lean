import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1126008766681940038) (lf 90117)) (node (lf 3288719377) (lf 9298140883638609985564) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 1157540564095877158) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 1125977980356362254) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 9371909852132142661672) (lf 12416639145) (lf 12416639145)) (node (lf 12544308438262711230546) (lf 1098989368410800202) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672183) (lf 1044919783193903130) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119857371906203) (lf 963877534855512118) (lf 119857371906203) (lf 119857371906203)) (node (lf 96718788214909369626001440) (lf 9371927876426256826426) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909905947) (lf 90169349013516) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245757) (lf 882796793678037030) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1324087979945549858) (lf 7600878292670588829712) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 8486466157489704943750) (lf 1157515273717448718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14966972575) (lf 9076491716680959082510) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 1126015363751493682) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 9076843030437243453514) (lf 13356032135)) (node (lf 16174686353) (lf 7527091324072197799966) (lf 16174686353) (lf 16174686353)) (node (lf 936862535504150670) (lf 111055640870945) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13429788193594314408012) (lf 9002749782979330211866) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927837190414786694) (lf 3506559) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 138001394393243) (lf 9150512897748741242926) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443416773) (lf 1157559260223012968) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950812216) (lf 7305658340891777351716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832345229) (lf 981896882039767116) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 9150548944137946316878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 122610245001371) (lf 1044912086343630860) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118423230) (lf 9076707902657212792870) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 31338833174565) (lf 6715317487938654404632) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399365) (lf 78072573599758) (lf 14027399365) (lf 14027399365)) (node (lf 1810593) (lf 91268994875406) (lf 1810593) (lf 1810593)) (node (lf 3309861) (lf 891820485607211076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812045835) (lf 3309923) (lf 1098993765584830546) (lf 1812045835)) (node (lf 12685058213) (lf 7600977379558972555294) (lf 12685058213) (lf 12685058213)) (node (lf 14027448521) (lf 891820489163980868) (lf 14027448521) (lf 14027448521)) (node (lf 1126035163149394130) (lf 1044919782925025306) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 14228357272) (lf 981871586225709086) (lf 14228357272) (lf 14228357272)) (node (lf 12685107373) (lf 9371846809433940754486) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068499) (lf 17249026170) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 8560181053094384680996) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104910) (lf 1080983764853276739) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11953832472922519257092) (lf 9372026973210245202010) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389369941) (lf 108861046964236) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 137450094542886) (lf 3252619) (lf 3252619))) (node (node (lf 15637749925) (lf 9372080980121890029592) (lf 15637749925) (lf 15637749925)) (node (lf 58829174300683) (lf 909815645750247450) (lf 58829174300683) (lf 58829174300683)) (node (lf 16443580645) (lf 8560172033800502018062) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 9224317900536851087428) (lf 3195187) (lf 3195187)))) (node (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 1126035154961088620) (lf 81000834017446539126980612)) (node (lf 135802505322663) (lf 7600842277067709333544) (lf 135802505322663) (lf 135802505322663)) (node (lf 133605361377491) (lf 1157540566243360838) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461493) (lf 8560181047596826542106) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14564139161) (lf 1080958476085649452) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 9150666024534118629430) (lf 8523341871) (lf 8523341871)) (node (lf 8120901705) (lf 9002650696090946486284) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 127554355527716) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 29139809902597) (lf 7895891089861657165840) (lf 29139809902597) (lf 29139809902597)) (node (lf 1468216364308684866) (lf 891801246301208588) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 6376087631) (lf 127552744914956) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 13288128562) (lf 3244303) (lf 3244303))) (node (node (lf 11611185293) (lf 6863008536317934354460) (lf 11611185293) (lf 11611185293)) (node (lf 59929625468997) (lf 882795697723179044) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642281) (lf 111060204470286) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 9076707920249398837318) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3293515) (lf 9076897071433748742214) (lf 548875)) (node (lf 7583703085) (lf 6862945487022662680606) (lf 7583703085) (lf 7583703085)) (node (lf 52232104501263) (lf 11141390374) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315742795) (lf 9076897040647423164430) (lf 7315742795) (lf 7315742795))) (node (node (lf 43433863536651) (lf 3342715) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416622745) (lf 8043618180232095678508) (lf 12416622745) (lf 12416622745)) (node (lf 14564368595) (lf 1157552661676752978) (lf 14564368595) (lf 14564368595)) (node (lf 140204310323415) (lf 9224416956638909235226) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286173) (lf 1135007169977540662) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 8855401035659521736776) (lf 1564833) (lf 1564833)) (node (lf 67626072629275) (lf 7453232280287582666764) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606779068) (lf 7748524314949199642662) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 127005338443943) (lf 7896044212248988041232) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 882783596853862414) (lf 57729259987013) (lf 57729259987013)) (node (lf 761937) (lf 7453223274187839537166) (lf 761937) (lf 761937)) (node (lf 3293467) (lf 1126027458379579442) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11342651527) (lf 3318163) (lf 1107996566927278154) (lf 11342651527)) (node (lf 1378133375302656034) (lf 9371765731446508404766) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1712209) (lf 127554154201138) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 7305658335394219212826) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429036952849072140) (lf 112163272884259) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856923) (lf 9372080992216517935150) (lf 16845856923) (lf 16845856923)) (node (lf 65426915254343) (lf 1319020) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554777) (lf 91270471270436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 4228112411) (lf 1144026463994478659) (lf 4228112411) (lf 4228112411)) (node (lf 614467) (lf 9372062995410194464846) (lf 614467) (lf 614467)) (node (lf 138003407855771) (lf 1107962482066341900) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 115459861659686) (lf 1056893) (lf 1056893))) (node (node (lf 101716168335525) (lf 6862900447727854010392) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638077641) (lf 9530515470) (lf 15638077641) (lf 15638077641)) (node (lf 2105553) (lf 891790796242960398) (lf 2105553) (lf 2105553)) (node (lf 3227943) (lf 9224263857341322543172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033385995) (lf 3260777) (lf 135254024044626) (lf 5033385995)) (node (lf 3825655859) (lf 8855364983772758523934) (lf 3825655859) (lf 3825655859)) (node (lf 16174948557) (lf 945863684692525124) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 1107970178647736346) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691241497) (lf 774711499381112872) (lf 3691241497) (lf 3691241497)) (node (lf 12685058205) (lf 8043708257722201391158) (lf 12685058205) (lf 12685058205)) (node (lf 999917878962176198) (lf 1157562559697469558) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727731871803) (lf 9076689887159191650340) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 1144034160575987779) (lf 270365) (lf 270365)) (node (lf 125907840344261) (lf 9372081032898448162936) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 7748542315054057996300) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 909834881834975282) (lf 3318163) (lf 3318163))) (node (node (lf 12483674284) (lf 6862900449926877265948) (lf 12483674284) (lf 12483674284)) (node (lf 99740291179273090748661770) (lf 88521021685786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 9076680867865308987406) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 9076843027138708570180) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552868493) (lf 3277173) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252279746726) (lf 8855256902879259574312) (lf 135252279746726) (lf 135252279746726)) (node (lf 1089990970819895490) (lf 13288874054) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9150688575524852891828) (lf 9076689881661633511450) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50029859676187) (lf 1144008871808360492) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 9372080996614564446262) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 693631311784656908) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 135250937036836) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10773132750418740527108) (lf 8043483056850111528976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486189767) (lf 1044923633632083980) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376054815) (lf 135249326424076) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 945866977925742642) (lf 3457297) (lf 3457297))) (node (node (lf 26941189316623) (lf 7822257242551085383708) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 141298250907684) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361844068098088) (lf 8560235084195285319694) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293509) (lf 115462009143366) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 2483134469) (lf 3162451) (lf 945866979670638666) (lf 2483134469)) (node (lf 11879702701) (lf 7895981169550786134046) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 1107976778603741222) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722712109) (lf 738675004639838234) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 134704470319301) (lf 17248698450) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957968363702) (lf 1125984577426128922) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164998020239958042) (lf 981886979388497978) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548449) (lf 9298086866831360507980) (lf 1548449) (lf 1548449)) (node (lf 138003542139091) (lf 91268860657676) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889002893577470014) (lf 9002902911963730853926) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 127005338427527) (lf 7896134284241535614992) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098593321028) (lf 891801246435426318) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827037) (lf 9002749776382260445198) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 16375513138) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13490266257) (lf 3473761) (lf 137452510462026) (lf 13490266257)) (node (lf 64325255864357) (lf 7896044219945569435678) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465169) (lf 1318962) (lf 5436465169) (lf 5436465169)) (node (lf 140753663295664) (lf 747682207786909722) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 11879456909) (lf 1143993478645571600) (lf 11879456909) (lf 11879456909)) (node (lf 4094124061) (lf 9298077846437966217268) (lf 4094124061) (lf 4094124061)) (node (lf 5839151175) (lf 141303619682412) (lf 5839151175) (lf 5839151175)) (node (lf 136905775325369) (lf 891802890870865956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375596047) (lf 1080977167783411779) (lf 6375596047) (lf 6375596047)) (node (lf 1663171) (lf 9150566962934502342742) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675162) (lf 8560172032700990390284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 9003056034351061729318) (lf 2105597) (lf 2105597))) (node (node (lf 128104984289447) (lf 7527091320773662916632) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033081294923) (lf 1107974028549603342) (lf 50033081294923) (lf 50033081294923)) (node (lf 194620672196642) (lf 78072573739022) (lf 194620672196642) (lf 194620672196642)) (node (lf 3408169) (lf 9002920942854914785348) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42333143932939) (lf 3244397) (lf 1099005860212736104) (lf 42333143932939)) (node (lf 4228309043) (lf 8043744273325080887326) (lf 4228309043) (lf 4228309043)) (node (lf 16174948497) (lf 141300398391364) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 8560172040397571784730) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 152835740385304) (lf 1080956277062393896) (lf 152835740385304) (lf 152835740385304)) (node (lf 16980091037) (lf 7896161326730020814902) (lf 16980091037) (lf 16980091037)) (node (lf 1108007568553951430) (lf 639588116256112652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 67627146502203) (lf 909817291930681380) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319069) (lf 1144046255204073507) (lf 1319069) (lf 1319069)) (node (lf 954875284611965122) (lf 725157614727577612) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853149) (lf 9076707888363561631756) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 13153894450) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 8043492070646436053020) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 1157559254988521498) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15638257863) (lf 891790798793261070) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112161729937549) (lf 3277175) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655833) (lf 7600959370658021179432) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610195) (lf 1107994370789785670) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511255) (lf 111061009776666) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738740763) (lf 819754092724666420) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 8043708259921224646714) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 7748326142271943819276) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 1044926379994791974) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 98967590600869) (lf 6862900443329807499280) (lf 98967590600869) (lf 98967590600869)) (node (lf 127007083520135) (lf 10805673996) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967070935) (lf 693632411296284686) (lf 14967070935) (lf 14967070935)) (node (lf 3277079) (lf 1098989367538040882) (lf 3277079) (lf 3277079))) (node (node (lf 11879702671) (lf 9150422815860589019164) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 91270270042150) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 9076743918260092289038) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227975) (lf 1044943972449714246) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1368199) (lf 3293523) (lf 9224317903835385970762) (lf 1368199)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 107762944606258) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930637) (lf 7748371185964799000602) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 67623924949019) (lf 7600959373956556062766) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368581) (lf 1157560358258262098) (lf 14564368581) (lf 14564368581)) (node (lf 9372058511608756486326) (lf 9076897047244492931098) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12684861595) (lf 1080973869248479299) (lf 12684861595) (lf 12684861595)) (node (lf 2105529) (lf 9372026965513663807564) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 882782497342373900) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889951) (lf 8560199068592405823526) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1035927981128999046) (lf 8043744265628499492880) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512069) (lf 1157536164438687758) (lf 13490512069) (lf 13490512069)) (node (lf 1826977) (lf 7305658328797149446158) (lf 1826977) (lf 1826977)) (node (lf 3178789) (lf 1126035154961088562) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109962438246534) (lf 3162467) (lf 1044950569519480914) (lf 109962438246534)) (node (lf 11363716799950966136868) (lf 9297996769550045495326) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965257) (lf 135250735710258) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 9224119719063502241818) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474329) (lf 981891931620196380) (lf 14295474329) (lf 14295474329)) (node (lf 8389107765) (lf 8043618185729653817398) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 141304022384748) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 7453367401470543560740) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122608365592719) (lf 1135023662652096579) (lf 122608365592719) (lf 122608365592719)) (node (lf 42336097181701) (lf 9372026971011221946454) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241869909) (lf 7453376395475658784780) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 1098969576329019430) (lf 3187075) (lf 3187075))) (node (node (lf 11879653541) (lf 9371864807339775852568) (lf 11879653541) (lf 11879653541)) (node (lf 50032947060747) (lf 88521021210650) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990887) (lf 1125977980355887118) (lf 1990887) (lf 1990887)) (node (lf 3522857) (lf 945863681135755332) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 16375513196) (lf 42333143965709)) (node (lf 4228309031) (lf 9298140884738121613342) (lf 4228309031) (lf 4228309031)) (node (lf 1522263958689046594) (lf 1126007669787672644) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028021) (lf 9076680874462378754074) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1253401) (lf 900814488306475052) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 8855401025763917086774) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 7748272099076415275020) (lf 5973401625) (lf 5973401625)) (node (lf 13946306040904549089338) (lf 115459727441956) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 319523) (lf 1144052852273938499) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1157515273583230988) (lf 1630279) (lf 1630279)) (node (lf 16980353229) (lf 9002956940865608237068) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 909835981346619442) (lf 3383707) (lf 3383707))) (node (node (lf 11068532865974057410572) (lf 9371657643955939688476) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 1125984577896005658) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 9224263827654508593166) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 8560199086184591867974) (lf 3473729) (lf 3473729)))) (node (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825541145) (lf 8855364989270316662824) (lf 3825541145) (lf 3825541145)) (node (lf 64327403610181) (lf 111061479817290) (lf 64327403610181) (lf 64327403610181)) (node (lf 1684415537923154006) (lf 115459056353306) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10404369013426366930954) (lf 900819985864613942) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9371806279240076607646) (lf 9371909862027747311674) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711884953) (lf 9076491715581447454732) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 1125991174495420454) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 8043492064049366286352) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 1107974028415385612) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14967038159) (lf 8559982882616152113166) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 115455969345586) (lf 3408153) (lf 3408153))) (node (node (lf 105015105872015) (lf 8043735265026314502172) (lf 105015105872015) (lf 105015105872015)) (node (lf 936861435992506508) (lf 891803996489564198) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835670185) (lf 9224416950041839468558) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408201) (lf 9224416980828165046342) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 134153707094086) (lf 286725)) (node (lf 7583703087) (lf 9371927859933582409756) (lf 7583703087) (lf 7583703087)) (node (lf 44535523106831) (lf 1044926383820439590) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579047833768) (lf 134149948997646) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 9372026945722454507560) (lf 12416639129) (lf 12416639129)) (node (lf 12544308438262711230532) (lf 1157559258209747018) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 127553684439066) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952629915) (lf 981891933365026870) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564861) (lf 9372026955618059157562) (lf 1564861) (lf 1564861)) (node (lf 67626072694859) (lf 747674507313201164) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975708) (lf 107763280150566) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1324087980348203042) (lf 7822239221555506102288) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1646665) (lf 747686058359308302) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 9224065669270903930894) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 127550597431346) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10268844167) (lf 3359067) (lf 9224416983027188301898) (lf 10268844167)) (node (lf 32439284441139) (lf 7600878300367170224158) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378728590) (lf 111061479538738) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13429734148749316948012) (lf 9076536759274302636058) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354318991) (lf 3539327) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325083) (lf 9371873826633658515502) (lf 12819325083) (lf 12819325083)) (node (lf 9003002018649834406084) (lf 1157560359734657128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445145505848) (lf 7453232293481722200100) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 1080976068271767619) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 9298122896727891165262) (lf 1597507) (lf 1597507)) (node (lf 138003676356763) (lf 76973062111244) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153061708849987774) (lf 9224281855247157641254) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 57727112241189) (lf 6862891440528599253016) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 88520216379406) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777873) (lf 9002758783581515202574) (lf 1777873) (lf 1777873)) (node (lf 3326245) (lf 108864805060676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033271307) (lf 3342691) (lf 1108000964973789266) (lf 5033271307)) (node (lf 16443154597) (lf 7896125284738862252062) (lf 16443154597) (lf 16443154597)) (node (lf 16174948559) (lf 909834881834975265) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 84669643505690) (lf 2007157) (lf 2007157))) (node (node (lf 116560313417880) (lf 981891931754414110) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107357) (lf 7896125297933001785398) (lf 12685107357) (lf 12685107357)) (node (lf 135804116164807) (lf 1157560360539963508) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979451) (lf 891802893421166628) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999903581619609742) (lf 1080983770423492698) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 11953868501719538221060) (lf 9372081016405773746266) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6241820701) (lf 9002902897670079692812) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 9224471006431507546150) (lf 3260675) (lf 3260675))) (node (node (lf 15637881001) (lf 6346391615862070296604) (lf 15637881001) (lf 15637881001)) (node (lf 58829979607051) (lf 945844442769276954) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638241477) (lf 882783599538503694) (lf 15638241477) (lf 15638241477)) (node (lf 3227955) (lf 1044942872938086468) (lf 3227955) (lf 3227955)))) (node (node (node (lf 81000834017453136196747268) (lf 3506545) (lf 137455329034356) (lf 81000834017453136196747268)) (node (lf 104465954168998) (lf 7895990182247599030312) (lf 104465954168998) (lf 104465954168998)) (node (lf 8929206034056162730178) (lf 1157552660871446598) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 891797395863027738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 1116987273641484332) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 9372026953419035902006) (lf 8523341855) (lf 8523341855)) (node (lf 5973286937) (lf 9076437672385918910476) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 11006738468) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10773132750418941878306) (lf 5829873768000938803216) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1468220762355195970) (lf 909815644810723340) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523604059) (lf 9396125708) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 1098987168514752562) (lf 3375377) (lf 3375377))) (node (node (lf 12684992653) (lf 7896026204447548293148) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 891802896977936420) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 9002920913168100835342) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 9224281872839343685702) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1161964990027087876) (lf 3342667) (lf 9224471024023693590598) (lf 1161964990027087876)) (node (lf 3288670225) (lf 8043537107742221467678) (lf 3288670225) (lf 3288670225)) (node (lf 12322848423588720623686) (lf 17248337958) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 8255266891) (lf 9224470993237368012814) (lf 8255266891) (lf 8255266891))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622837) (lf 9371864818334892130348) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785989) (lf 115459526328402) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310323383) (lf 10335649818) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 33537051025421) (lf 1144014369366499382) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 9150548940839411433544) (lf 2105535) (lf 2105535)) (node (lf 104575551798932480008470554) (lf 7748380185467472363532) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609204125884) (lf 8560181054193896308774) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 127004935774343) (lf 8043618164838932889616) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877828) (lf 882794047180668942) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1056857) (lf 7748371179367729233934) (lf 1056857) (lf 1056857)) (node (lf 3326235) (lf 884786) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13490135175) (lf 3375457) (lf 1126010965705195594) (lf 13490135175)) (node (lf 1378133375436873762) (lf 7379535385880762466334) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465229) (lf 141302814277682) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161131920359472) (lf 7453232287984164061210) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10035389090458612408332) (lf 1080943082922860560) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1126004373065261210) (lf 9371765743541136310324) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401671) (lf 1056876) (lf 5973401671) (lf 5973401671)) (node (lf 136905775554745) (lf 9002758795676143108132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6375596059) (lf 1144026468625399884) (lf 6375596059) (lf 6375596059)) (node (lf 680003) (lf 9372081009808703979598) (lf 680003) (lf 680003)) (node (lf 138003407790235) (lf 1125976880844259340) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056889) (lf 9224317884044176670758) (lf 1056889) (lf 1056889))) (node (node (lf 11342766245) (lf 7600770210677578252312) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 17248141326) (lf 15638143177) (lf 15638143177)) (node (lf 1712289) (lf 909805195020877838) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 7748542345840383574084) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155085) (lf 3342697) (lf 137453047332946) (lf 1155085)) (node (lf 3825655847) (lf 9150512888952648220702) (lf 3825655847) (lf 3825655847)) (node (lf 14027432081) (lf 1044942876494856260) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 1125984577425653786) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838725145) (lf 819747495654899752) (lf 5838725145) (lf 5838725145)) (node (lf 16980091061) (lf 9150512902146787754038) (lf 16980091061) (lf 16980091061)) (node (lf 1108007568621101266) (lf 5682236762817187397644) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827243630683) (lf 9224263839749136498724) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 270361) (lf 1144034165206794330) (lf 270361) (lf 270361)) (node (lf 125908377215173) (lf 141302814277665) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853205) (lf 8560199054298754662412) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 945863679390810162) (lf 3326211) (lf 3326211))) (node (node (lf 1425580) (lf 7526983236581629083676) (lf 1425580) (lf 1425580)) (node (lf 99740291233316286277107722) (lf 10805788698) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15369543845) (lf 7453376396575170412558) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 13154222148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552966797) (lf 3309941) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 9150404808059149271080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1089990970954113218) (lf 17248600134) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298262528114529304756) (lf 9224263834251578359834) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50031738724379) (lf 981891932828155950) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 8043681238323460374586) (lf 17114325179) (lf 17114325179)) (node (lf 16711885015) (lf 7231817308207136849932) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 137449960325156) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 113812943986823) (lf 1157552656979132428) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523604047) (lf 137448349712396) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 1044946171204288562) (lf 3490065) (lf 3490065))) (node (node (lf 34637770711055) (lf 7896044218846057807900) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849541) (lf 11007172644) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621357445551554600) (lf 945833994321805326) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342661) (lf 9002956972751445442630) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 4630618117) (lf 3195219) (lf 115462277578826) (lf 4630618117)) (node (lf 11879702697) (lf 8043555122140730982430) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 1157560355305472038) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792478797) (lf 7231862351899992031258) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 14295916741) (lf 1098993768604794962) (lf 14295916741) (lf 14295916741)) (node (lf 9372063017957968232630) (lf 134150754304026) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 85837127663781805736280076) (lf 981891933633462330) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 9371900864724097204300) (lf 2105533) (lf 2105533)) (node (lf 121510733439131) (lf 9002758782482003574796) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634616894) (lf 9076689888258703278118) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 819750800968704134) (lf 8855364976076177129488) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 909805195020738574) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 9224110705267177717774) (lf 1827033) (lf 1827033)) (node (lf 3473693) (lf 16509747250) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13490266265) (lf 3490145) (lf 9076897073632771997770) (lf 13490266265)) (node (lf 11363464596172608782372) (lf 8043618172535514284062) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436448841) (lf 2105394) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011328954544) (lf 91269800181786) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14026940557) (lf 837753098071392280) (lf 14026940557) (lf 14026940557)) (node (lf 8389107771) (lf 9371864822732938641460) (lf 8389107771) (lf 8389107771)) (node (lf 7986667603) (lf 135250735710316) (lf 7986667603) (lf 7986667603)) (node (lf 136905641107641) (lf 11006263332) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375858207) (lf 1135020364117164099) (lf 6375858207) (lf 6375858207)) (node (lf 1728707) (lf 9298140915524447191126) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029609626) (lf 107761535320076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 9076843010646034153510) (lf 2105593) (lf 2105593))) (node (node (lf 12416524455) (lf 7600878297068635340824) (lf 12416524455) (lf 12416524455)) (node (lf 58829174317131) (lf 1125988427059118094) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892581) (lf 9529868302) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 9076707919149887209540) (lf 3424553) (lf 3424553)))) (node (node (node (lf 15944059559941) (lf 3309933) (lf 1108013059601694824) (lf 15944059559941)) (node (lf 3691405351) (lf 8855401012569777553438) (lf 3691405351) (lf 3691405351)) (node (lf 1728595) (lf 13154656324) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 882790196608270362) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 152837887868952) (lf 1116985074618228776) (lf 152837887868952) (lf 152837887868952)) (node (lf 4228341815) (lf 9150539923744552026166) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 7231763265011608305676) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445885018) (lf 111061680865316) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1319065) (lf 1144046255204073539) (lf 1319065) (lf 1319065)) (node (lf 1026932878649893058) (lf 1157503178955145228) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14832804045) (lf 8560235083095773691916) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 1098986069003108402) (lf 3482023) (lf 3482023))) (node (node (lf 59926672416781) (lf 8855148809891132719132) (lf 59926672416781) (lf 59926672416781)) (node (lf 113263389532354) (lf 1107974029354909722) (lf 113263389532354) (lf 113263389532354)) (node (lf 15638257831) (lf 108861181181966) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 135253084520516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112161730035853) (lf 3309943) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825639465) (lf 7896107275837910876200) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 1157560357452955718) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511223) (lf 9002920919765170602010) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738707979) (lf 981891933230809140) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819226783) (lf 8043735281518988918842) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 8559982881516640485388) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 91266713272358) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 125355869667493) (lf 7526983229984559317008) (lf 125355869667493) (lf 125355869667493)) (node (lf 127008023109831) (lf 17248124940) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 7231817309306648477710) (lf 14967070927) (lf 14967070927)) (node (lf 3293463) (lf 1107996566926999602) (lf 3293463) (lf 3293463))) (node (node (lf 12819226791) (lf 9297996768450533867548) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 141298384650278) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 1044913186124136462) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 127556637229126) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1630343) (lf 3342675) (lf 1044946171472969802) (lf 1630343)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 108856349179937) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727060930605) (lf 8560027925209495666714) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 11585104751533025091634) (lf 7896107279136445759534) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16443449557) (lf 1126015366369067090) (lf 16443449557) (lf 16443449557)) (node (lf 2039929) (lf 9224470999834437779482) (lf 2039929) (lf 2039929))) (node (node (lf 14832345243) (lf 1117002666804314179) (lf 14832345243) (lf 14832345243)) (node (lf 1450145) (lf 9372062994310682837068) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 891789696731332620) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 909818391442309158) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035927981531652230) (lf 9372026932528314974224) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270279) (lf 945844441963970574) (lf 14564270279) (lf 14564270279)) (node (lf 1810649) (lf 7453232281387094294542) (lf 1810649) (lf 1810649)) (node (lf 3195173) (lf 7453376426261984362564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109962438312070) (lf 3195235) (lf 127557442535506) (lf 109962438312070)) (node (lf 12416622757) (lf 9371783745845017919518) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 141303753916466) (lf 5436416017) (lf 5436416017)) (node (lf 16846348531) (lf 882790193923768346) (lf 16846348531) (lf 16846348531))) (node (node (lf 14295670937) (lf 1134992876326117404) (lf 14295670937) (lf 14295670937)) (node (lf 8389107757) (lf 7896107283534492270646) (lf 8389107757) (lf 8389107757)) (node (lf 135804250415315) (lf 17248977012) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854496202495295672) (lf 107763145932836) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 855771900802187406) (lf 1144030862041055299) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 46734143692805) (lf 9298276023513268551766) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369947) (lf 7748524300655548481548) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 1125991174495895590) (lf 3195139) (lf 3195139))) (node (node (lf 128104984289445) (lf 7896134288639582126104) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829040082955) (lf 141297579343898) (lf 58829040082955) (lf 58829040082955)) (node (lf 1892547) (lf 7305793436785970806798) (lf 1892547) (lf 1892547)) (node (lf 3440941) (lf 115461874925636) (lf 3440941) (lf 3440941)))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 16509747308) (lf 42334217707533)) (node (lf 7986470967) (lf 9371927861033094037534) (lf 7986470967) (lf 7986470967)) (node (lf 1522266157712302146) (lf 909835987185123398) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641205973) (lf 9224254827052323602458) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1261056277933719577) (lf 918828887084392492) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228309023) (lf 9150548930943806783542) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 8559928838321111941132) (lf 5973385289) (lf 5973385289)) (node (lf 139105067032763) (lf 9076743930354720194596) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 747686058225090572) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 9076743917160580661260) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 945864778902454322) (lf 3178765) (lf 3178765))) (node (node (lf 11879686309) (lf 8043537106642709839900) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 747687706754334756) (lf 59928551710789) (lf 59928551710789)) (node (lf 1108013067185733798) (lf 7748542316153569624078) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3506497) (lf 909835983628353606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 25839664226315) (lf 3473785) (lf 25839664226315) (lf 25839664226315)) (node (lf 8120639529) (lf 9150512894450206359592) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 141300801044554) (lf 64327672045637) (lf 64327672045637)) (node (lf 1684412239320891446) (lf 9002956948562189631514) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10404369013426501148682) (lf 918841538581725238) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516157) (lf 8855419042361449857082) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 9224065668171392303116) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 7305793449980110340134) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30239724216359) (lf 7895963147455695224848) (lf 30239724216359) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 1125988426924900364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587351) (lf 693632415188598798) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 14093533234) (lf 3424537) (lf 3424537))) (node (node (lf 855780697969049742) (lf 8043744272225569259548) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 990906280989769868) (lf 1157533967026012198) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579048063176) (lf 9530343438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457353) (lf 13288439878) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 135253218738246) (lf 548869)) (node (lf 3288703017) (lf 9372026939125384740892) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534087) (lf 1157552658723962918) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150666052578913616040) (lf 135249460641806) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 25840603750411) (lf 3244411) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622839) (lf 9372080988917983051816) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530437) (lf 1107996569813041226) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421719) (lf 9003056027753991962650) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119859250954395) (lf 1080963973643788342) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564857) (lf 9372080998813587701818) (lf 1564857) (lf 1564857)) (node (lf 50033349713947) (lf 7231871351402665394188) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975676) (lf 9224254833649393369126) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100617059377319) (lf 7896026197850478526480) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 88520215904270) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 6125057700878335901710) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 15570108466) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11342585991) (lf 3391835) (lf 13556875338) (lf 11342585991)) (node (lf 11289668611578937106466) (lf 7896026205547059920926) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 999913480378695822) (lf 111059332055090) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13429788191944845393964) (lf 9224110711864247484442) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 927837191354310790) (lf 107212047671312) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16845889723) (lf 8855401021365870575662) (lf 16845889723) (lf 16845889723)) (node (lf 1761367) (lf 1126027460996972648) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 8560036937906308562980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 9371909873022863589454) (lf 565315) (lf 565315)) (node (lf 138003407855819) (lf 9395650572) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 8560235097389424853030) (lf 2105473) (lf 2105473))) (node (node (lf 10920940896786848227366) (lf 7895909108658213191704) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14564270277) (lf 9529729038) (lf 14564270277) (lf 14564270277)) (node (lf 2105561) (lf 9076545759876487626766) (lf 2105561) (lf 2105561)) (node (lf 3162407) (lf 9002902928456405270596) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1812062219) (lf 3178857) (lf 1126015363751706706) (lf 1812062219)) (node (lf 1098981675520925860) (lf 9371864810638310735902) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448465) (lf 909834887673495620) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 10335174682) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14228553880) (lf 1116979577060089886) (lf 14228553880) (lf 14228553880)) (node (lf 16980091067) (lf 9371864823832450269238) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068487) (lf 1126034058066739316) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732002907) (lf 108862657576996) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1318945) (lf 1135026961187029059) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 9372063014101892137072) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8389369933) (lf 9076689873965052117004) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 9224480013630762303526) (lf 3285391) (lf 3285391))) (node (node (lf 8560118009301034123428) (lf 6641539521041959993372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99740291233317385855918146) (lf 1157540563290570778) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638241445) (lf 107761669537806) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 127556503011396) (lf 3277107) (lf 3277107)))) (node (node (node (lf 95118293082253) (lf 3539313) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287311014) (lf 7379517376979811090472) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 981902380739748034) (lf 108862456561734) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298276040563618513076) (lf 108861986488346) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 17044376608779) (lf 1135001672419213347) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325111) (lf 9298276005921082507318) (lf 12819325111) (lf 12819325111)) (node (lf 8120901657) (lf 9224011624975863758860) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 1098968476817391652) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10773096719422698307588) (lf 6715317483540607893520) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1468220762757849154) (lf 945844441829752844) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 6376087583) (lf 1098955282677858316) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 1107994367903711282) (lf 3408145) (lf 3408145))) (node (node (lf 846773498580074636) (lf 8043600157037493141532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 909817295487451172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500509225) (lf 9076707889463073259534) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 8560235114981610897478) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 9224480031222948347974) (lf 1597575)) (node (lf 7583703081) (lf 6862963501421172195358) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 1098969579348983846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930667) (lf 9224480000436622770190) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593097067841052682) (lf 3391869) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416524441) (lf 9150548925446248644652) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206611) (lf 141301337915474) (lf 134705007206611) (lf 134705007206611)) (node (lf 135805189939383) (lf 1098962979259252762) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129237069837) (lf 1144021519950659638) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 9372026963314640552008) (lf 1548473) (lf 1548473)) (node (lf 104576584825608357357895706) (lf 8560036924712169029644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 891803992932794406) (lf 2089087) (lf 2089087))) (node (node (lf 100617059360903) (lf 7600959357463881646096) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532530700077023300) (lf 882783600947789838) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 729121) (lf 738668411462385678) (lf 729121) (lf 729121)) (node (lf 3375389) (lf 134148204101682) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490266247) (lf 3408225) (lf 134153975529546) (lf 13490266247)) (node (lf 1482805) (lf 7527109338470707314718) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 10805411890) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 7748380193164053757978) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956877) (lf 1134986279256350736) (lf 9731956877) (lf 9731956877)) (node (lf 4094124085) (lf 8043618184630142189620) (lf 4094124085) (lf 4094124085)) (node (lf 52232641470535) (lf 2105452) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775456473) (lf 9076545771971115532324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882915343) (lf 963883575726948387) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 9372026969911710318676) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675210) (lf 7305793435686459179020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 1044926380263669798) (lf 1056881) (lf 1056881))) (node (node (lf 128104447402149) (lf 7895918115857467949080) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 1098966829294845966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9445732885817342951584) (lf 945833992576712718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309863) (lf 8560199085085080240196) (lf 3309863) (lf 3309863)))) (node (node (node (lf 15944059559947) (lf 3178861) (lf 9076897078030818508882) (lf 15944059559947)) (node (lf 65424767508519) (lf 9371873817837565493278) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 1157552660737228868) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 7305793443383040573466) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 5838921753) (lf 900812289283219496) (lf 5838921753) (lf 5838921753)) (node (lf 12684992669) (lf 9298086854736732602422) (lf 12684992669) (lf 12684992669)) (node (lf 1108004270019068102) (lf 6051171644292049518604) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827243630651) (lf 7748542328248197529636) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 270353) (lf 1117024657037197379) (lf 270353) (lf 270353)) (node (lf 125908377247941) (lf 2105377) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853197) (lf 909804097791148044) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1044942872669356082) (lf 3350935) (lf 3350935))) (node (node (lf 1523884) (lf 7822131141761518780444) (lf 1523884) (lf 1523884)) (node (lf 99740291233317385788735498) (lf 17248239642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1099005867796758692) (lf 7748524301755060109326) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424565) (lf 1098986069003436100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 94568470151309) (lf 3211639) (lf 94568470151309) (lf 94568470151309)) (node (lf 135252682399910) (lf 9371765736944066543656) (lf 135252682399910) (lf 135252682399910)) (node (lf 1744981) (lf 1098987171535028294) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 8560199061995336056858) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673615371) (lf 1080959575597277230) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819292335) (lf 9371864826031473524794) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 7305604284502109274124) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 882796790993535014) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 125905692598437) (lf 6346391609265000529936) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 88520082161676) (lf 127008023060679) (lf 127008023060679)) (node (lf 6375989279) (lf 6051225688587089690638) (lf 6375989279) (lf 6375989279)) (node (lf 3211543) (lf 111057922768946) (lf 3211543) (lf 3211543))) (node (node (lf 1360121175547961358) (lf 8043618171436002656284) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 112713566560397) (lf 17248321572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361843598065704) (lf 115458251046926) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162439) (lf 9076743949046417866822) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 4630814725) (lf 3227987) (lf 9002956974950468698186) (lf 4630814725)) (node (lf 11879702673) (lf 7527055295275178770462) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 1125991177113255974) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792478765) (lf 7305649328194964455450) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 33539064487963) (lf 7600878309163263246382) (lf 33539064487963) (lf 33539064487963)) (node (lf 16443416787) (lf 1157559258746617938) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 135250265948186) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020239958028) (lf 1080966172667043898) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 9371909871923351961676) (lf 1515697) (lf 1515697)) (node (lf 138003542139083) (lf 9076545758776975998988) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889002893577273406) (lf 9224263840848648126502) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1035927981531660455) (lf 9150512881256066826256) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 909815644944941070) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 747675606824828942) (lf 1827025) (lf 1827025)) (node (lf 3490077) (lf 16778215474) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92369178460294) (lf 3514795) (lf 9224471026222716846154) (lf 92369178460294)) (node (lf 93091568025198314593337380) (lf 8855274911780210950174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965261) (lf 134149076582450) (lf 7583965261) (lf 7583965261)) (node (lf 16577896691) (lf 9002758790178584969242) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850316) (lf 878288799225069596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074925) (lf 9372026952319524274228) (lf 4094074925) (lf 4094074925)) (node (lf 6376054855) (lf 141303753916524) (lf 6376054855) (lf 6376054855)) (node (lf 9445854497302812360920) (lf 1107975676205875236) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614550798350) (lf 1144027563506122819) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 9371927891819419615318) (lf 1613893) (lf 1613893)) (node (lf 9224362949183415074970) (lf 9002893890470824935436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105585) (lf 9224416963235979001894) (lf 2105585) (lf 2105585))) (node (node (lf 128105521160359) (lf 9371765728147973521432) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435877294091) (lf 738678859909857306) (lf 43435877294091) (lf 43435877294091)) (node (lf 1990885) (lf 1098956382189010958) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 9224281871739832057924) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42332338626565) (lf 3342701) (lf 1126027458379612264) (lf 42332338626565)) (node (lf 65424633258023) (lf 8855419026968287068190) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 17248583748) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 107762474844186) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 152837888065560) (lf 1134999473396146216) (lf 152837888065560) (lf 152837888065560)) (node (lf 4228341807) (lf 9371900852629469298742) (lf 4228341807) (lf 4228341807)) (node (lf 5973401673) (lf 7305550241306580729868) (lf 5973401673) (lf 5973401673)) (node (lf 13946306041455445753914) (lf 9224281854147646013476) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1319057) (lf 1144046259834699888) (lf 1319057) (lf 1319057)) (node (lf 1026937276696404162) (lf 725164211797442572) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16980353237) (lf 945832894810177548) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 1107993268392067122) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723173) (lf 9150296715071022415900) (lf 59927477723173) (lf 59927477723173)) (node (lf 119860459299010) (lf 1125984577425514522) (lf 119860459299010) (lf 119860459299010)) (node (lf 16577781959) (lf 9002902898769591320590) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 137452107808836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 9371846801737359360040) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045651) (lf 1126008769299300422) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440148023) (lf 8560235090792355086362) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10404224882845128286218) (lf 1116991671687995444) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325167) (lf 8043744288718243676218) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 84671790792716) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 11140481062) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125356406538405) (lf 7600770206279531741200) (lf 125356406538405) (lf 125356406538405)) (node (lf 118211393151111) (lf 1098966829160628236) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587355) (lf 7305604285601620901902) (lf 17114587355) (lf 17114587355)) (node (lf 3326231) (lf 1126010965704917042) (lf 3326231) (lf 3326231))) (node (node (lf 11745419407) (lf 9371783744745506291740) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989769924) (lf 882796797234806822) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803241) (lf 127552879132686) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 9003056051943247773766) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 11208351879) (lf 3391829) (lf 127556905664586) (lf 11208351879)) (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728646) (lf 108862456250418) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129722466349) (lf 738675008532152346) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908614) (lf 3408255) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685107355) (lf 7896134300734210031662) (lf 12685107355) (lf 12685107355)) (node (lf 134705007206597) (lf 141302814310504) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393833) (lf 9224480007033692536858) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386186381) (lf 1135017065582231619) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 9372081008709192351820) (lf 2105521) (lf 2105521)) (node (lf 122610245066907) (lf 909804095509250060) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 111061815083046) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1384489) (lf 9372080975723843518480) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1044923633766301710) (lf 15638012103) (lf 15638012103)) (node (lf 1810641) (lf 7748380186566983991310) (lf 1810641) (lf 1810641)) (node (lf 3227941) (lf 7748524331441874059332) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109962438312080) (lf 3228003) (lf 9224416987425234813010) (lf 109962438312080)) (node (lf 134702591025317) (lf 7600959365160463040542) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965201) (lf 137449758998578) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 891797393312727066) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295670941) (lf 837756396606275614) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 8855337975369133785142) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415303) (lf 17248993398) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 7453376408669798318116) (lf 2056315) (lf 2056315))) (node (node (lf 999887088878043278) (lf 981902379597906006) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 46734412128261) (lf 9372062999808240975958) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241869853) (lf 8560181039900245147660) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 134151559610406) (lf 3219847) (lf 3219847))) (node (node (lf 12416524453) (lf 8855401009271242670104) (lf 12416524453) (lf 12416524453)) (node (lf 58829979639883) (lf 882794047985975322) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990851) (lf 7453367389375915655182) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 9002956971651933814852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42333143932933) (lf 3441009) (lf 16778215532) (lf 42333143932933)) (node (lf 7986405415) (lf 9372026940224896368670) (lf 7986405415) (lf 7986405415)) (node (lf 1522266157846519874) (lf 1157536168196784198) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 7453376403172240179226) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1515673) (lf 927836086473351212) (lf 1515673) (lf 1515673)) (node (lf 8523341879) (lf 9298122883533751631926) (lf 8523341879) (lf 8523341879)) (node (lf 8120901717) (lf 639588120148426764) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 9224317882944665042980) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1351717) (lf 5756068777307456864272) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419458) (lf 88520081686540) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16980353181) (lf 9224317869750525509644) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 1044943972181000242) (lf 3244301) (lf 3244301))) (node (node (lf 11879686285) (lf 8043555121041219354652) (lf 11879686285) (lf 11879686285)) (node (lf 42336231399437) (lf 90170758414372) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 8560199055398266290190) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 111063962566726) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43431850270731) (lf 3506553) (lf 43431850270731) (lf 43431850270731)) (node (lf 8120639513) (lf 8855401018067335692328) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400632900) (lf 13557309514) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684415537855774774) (lf 9076743924857162055706) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120409073901723) (lf 954863182198366262) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 9150566947541339553850) (lf 516153) (lf 516153)) (node (lf 51133398278171) (lf 6125057699778824273932) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792886373586534460) (lf 7453367402570055188518) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10846928735012546469922) (lf 7895990169053459496976) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8486430125394151096454) (lf 725164211931660302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038111) (lf 84671925010446) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 1098993765584617522) (lf 3473689) (lf 3473689))) (node (node (lf 3288719405) (lf 8855419025868775440412) (lf 3288719405) (lf 3288719405)) (node (lf 990904631520952460) (lf 909818394999078950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9150666052579048063144) (lf 1098956382189486094) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490121) (lf 1098987168515063878) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286731) (lf 3260747) (lf 137452242026566) (lf 286731)) (node (lf 3288702993) (lf 9372080982320913285148) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 141298385125414) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255283307) (lf 137448483930126) (lf 8255283307) (lf 8255283307))) (node (node (lf 43432789794827) (lf 3277179) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622761) (lf 9371765739143089799212) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771155) (lf 1157560357721391178) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805995245751) (lf 9076843004048964386842) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119859250970779) (lf 1116992771199623222) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564849) (lf 9371864833728054919240) (lf 1564849) (lf 1564849)) (node (lf 67626072694811) (lf 7305658327697637818380) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 7453376409769309945894) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 96218610196615) (lf 9371765723749927010320) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 141296774037518) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 7305649321597894688782) (lf 761945) (lf 761945)) (node (lf 3277083) (lf 1099005860212703282) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13490069639) (lf 3440987) (lf 1098989367538319434) (lf 13490069639)) (node (lf 1378131176279400482) (lf 8043600158137004769310) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 999912930287337614) (lf 115459526115378) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 7231871359099246788634) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 107212852977692) (lf 1187857) (lf 1187857)) (node (lf 138001528610971) (lf 9150548926545760272430) (lf 138001528610971) (lf 138001528610971)) (node (lf 48934106587207) (lf 1157562558757945448) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 747687705345048612) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080595983) (lf 1144026463994478627) (lf 2080595983) (lf 2080595983)) (node (lf 581699) (lf 9372026966613175435342) (lf 581699) (lf 581699)) (node (lf 120410684874907) (lf 1098955282677383180) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056895) (lf 945847188461338662) (lf 1056895) (lf 1056895))) (node (node (lf 10920940896786848227364) (lf 8043483061248158040088) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15638012101) (lf 10805690382) (lf 15638012101) (lf 15638012101)) (node (lf 1777825) (lf 882783596854001678) (lf 1777825) (lf 1777825)) (node (lf 3211559) (lf 9076689904751377694788) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5033287691) (lf 3211625) (lf 134154512400466) (lf 5033287691)) (node (lf 1499191) (lf 7896134291938117009438) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 909834885526011972) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 1098962979258777626) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14228553884) (lf 1134993975838007326) (lf 14228553884) (lf 14228553884)) (node (lf 12685058221) (lf 7896134305132256542774) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 1126035157578367094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732002875) (lf 9002902910864219226148) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270367) (lf 1135026965952036954) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 9372081028500401651824) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 9224263826554996965388) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 891820483057057842) (lf 3293443) (lf 3293443))) (node (node (lf 12550791341) (lf 6715326497336932417564) (lf 12550791341) (lf 12550791341)) (node (lf 99739700883462732043010058) (lf 1157552657918656538) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443547845) (lf 9002893891570336563214) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 9003056050843736145988) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112710479126669) (lf 3178869) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682408119) (lf 7896026211044618059816) (lf 135252682408119) (lf 135252682408119)) (node (lf 1089988771796639938) (lf 141300532609094) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9298276040563618382004) (lf 9002902905366661087258) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 32437673631771) (lf 1135001672419401772) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 9372062982216054931510) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 6125012663782550487052) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 134151425392676) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10773132748219717271556) (lf 6862891436130552741904) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393167559) (lf 1157540562351046668) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604055) (lf 134149814779916) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1126008766681628722) (lf 3440913) (lf 3440913))) (node (node (lf 1433647) (lf 9371765730346996776988) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 945846092506480676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361844068098120) (lf 9224281842053018107918) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260741) (lf 945864780647383110) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1589382) (lf 3359055) (lf 8560235117180634153034) (lf 1589382)) (node (lf 7583703057) (lf 7527046288075924013086) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720623630) (lf 1157559255793827878) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 62129722712141) (lf 6125057707475405668378) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622825) (lf 9298140892434703007788) (lf 16711622825) (lf 16711622825)) (node (lf 14832804051) (lf 14094180434) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363734) (lf 1107970178648211482) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478020867438799962124) (lf 963872580610580538) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548465) (lf 9372081006510169096264) (lf 1548465) (lf 1548465)) (node (lf 121510733439179) (lf 747674511205515276) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243728991) (lf 108862791794726) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 127005875364007) (lf 9371864802941729341456) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593321030) (lf 1157532865903755278) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 106390194915959185433296928) (lf 90169483231246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 135247849947186) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11342651537) (lf 3440993) (lf 135253487173706) (lf 11342651537)) (node (lf 64324987412517) (lf 7822257243650597011486) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 17247862834) (lf 7583965263) (lf 7583965263)) (node (lf 140753663492304) (lf 8560036932408750424090) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 11879456911) (lf 1134986279256612880) (lf 11879456911) (lf 11879456911)) (node (lf 4094124077) (lf 7600977391653600460852) (lf 4094124077) (lf 4094124077)) (node (lf 65426781003847) (lf 134151224066156) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 9224119724561060380708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228112399) (lf 981897981551394894) (lf 4228112399) (lf 4228112399)) (node (lf 1630403) (lf 9372081013107238862932) (lf 1630403) (lf 1630403)) (node (lf 8191345281055680184474) (lf 7748515293456293724172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105599) (lf 127554489745446) (lf 2105599) (lf 2105599))) (node (node (lf 11879653543) (lf 8043492068447412797464) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1157559254183215118) (lf 1663051) (lf 1663051)) (node (lf 876611) (lf 1044913185855258638) (lf 876611) (lf 876611)) (node (lf 3326247) (lf 111063828348996) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42332338626571) (lf 3195245) (lf 15570141288) (lf 42332338626571)) (node (lf 34638307680295) (lf 8043735266125826129950) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 107762944933956) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 7748515301152875118618) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 5838921759) (lf 981891932425502760) (lf 5838921759) (lf 5838921759)) (node (lf 16980091053) (lf 9371873831031705026614) (lf 16980091053) (lf 16980091053)) (node (lf 1108007568621101254) (lf 6124958620587021942796) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827243499579) (lf 8560199067492894195748) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 1135039055815114819) (lf 1319071) (lf 1319071)) (node (lf 8412670172896167502018) (lf 141303619682337) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353243) (lf 111060070252556) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 107759387836466) (lf 3416479) (lf 3416479))) (node (node (lf 1523886) (lf 7895918118056491204636) (lf 1523886) (lf 1523886)) (node (lf 120410416455883) (lf 1098966830100152346) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 8560181040999756775438) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 1107993268392394820) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112160656195725) (lf 3252619) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 1157559257941311558) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 909811794372542490) (lf 2023543) (lf 2023543))) (node (node (lf 50029859659787) (lf 1135002771931029550) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819292319) (lf 7896134307331279798330) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 7453178237092054122508) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 891803990382493734) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 125906229502117) (lf 6715326490739862650896) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 141296640294924) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523603999) (lf 6125012664882062114830) (lf 8523603999) (lf 8523603999)) (node (lf 3227927) (lf 13556596786) (lf 3227927) (lf 3227927))) (node (node (lf 11879702695) (lf 8855274910680699322396) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 1157559255659610148) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915945) (lf 9002956941965119864846) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211591) (lf 9224317901636362715206) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1171591) (lf 3277139) (lf 9076743951245441122378) (lf 1171591)) (node (lf 16174686383) (lf 7895990176750040891422) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 1157562554328760358) (lf 122609439695047) (lf 122609439695047)) (node (lf 59930564993069) (lf 7453223280784909303834) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113810124955783) (lf 3539325) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638576115739) (lf 9371765740242601426990) (lf 34638576115739) (lf 34638576115739)) (node (lf 134704738771141) (lf 1108000967859552338) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372063017957162926262) (lf 137449289236506) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10537361549) (lf 1135009369000796218) (lf 10537361549) (lf 10537361549)) (node (lf 1515681) (lf 9371927886321861476428) (lf 1515681) (lf 1515681)) (node (lf 138003542139035) (lf 9224119711366920847372) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889002893308837950) (lf 7748542329347709157414) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1035923583082487942) (lf 9371873810140984098832) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 909805198712061966) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105567) (lf 7231871352502177021966) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 1126034055449444402) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109961364504710) (lf 3539297) (lf 9224480033421971603530) (lf 109961364504710)) (node (lf 11363716799950966136882) (lf 9150422816960100646942) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436448785) (lf 141303619682354) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 9076545766473557393434) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147990681) (lf 878304192388087836) (lf 12147990681) (lf 12147990681)) (node (lf 4094074909) (lf 9372080995515052818484) (lf 4094074909) (lf 4094074909)) (node (lf 7986667591) (lf 137449758998636) (lf 7986667591) (lf 7986667591)) (node (lf 9445854497302812229816) (lf 7305793448880598712356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014032031887) (lf 1117009263874179139) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 9150666042126304673878) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956382669815962) (lf 9076680866765797359628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 11140956198) (lf 3162371) (lf 3162371))) (node (node (lf 15637749927) (lf 8043618169236979400728) (lf 15637749927) (lf 15637749927)) (node (lf 58829979623499) (lf 747686059164614682) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876163) (lf 1107963581577969678) (lf 1876163) (lf 1876163)) (node (lf 3506473) (lf 8560235113882099269700) (lf 3506473) (lf 3506473)))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 137454523727976) (lf 24740957921293)) (node (lf 7986405427) (lf 9150566932148176764958) (lf 7986405427) (lf 7986405427)) (node (lf 12470404365078758056002) (lf 1157559257807093828) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104933028053) (lf 9002893898167406329882) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 152837888065566) (lf 1144006672785104936) (lf 152837888065566) (lf 152837888065566)) (node (lf 4228341791) (lf 8043744286519220420662) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 7453124193896525578252) (lf 8120901719) (lf 8120901719)) (node (lf 13946297033705294348346) (lf 8560235096289913225252) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 303139) (lf 1135043453861691459) (lf 303139) (lf 303139)) (node (lf 1026937276964839618) (lf 738678858970333196) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14832803997) (lf 115458116829196) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 1126007667169984562) (lf 3547567) (lf 3547567))) (node (node (lf 59926403915789) (lf 9297870667660967264284) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593516738) (lf 1125988427864424474) (lf 119860593516738) (lf 119860593516738)) (node (lf 16577781927) (lf 9076689875064563744782) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 7748542346939895201862) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 9371864816135868874792) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 945866983227408458) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 945840591391571994) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10404368998033204142090) (lf 1135006070465912884) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325151) (lf 9298122885732774887482) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 9002704739286475030540) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419772) (lf 1098969576328544294) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125356406571173) (lf 7895918111459421437968) (lf 125356406571173) (lf 125356406571173)) (node (lf 127008023044231) (lf 1157559254048997388) (lf 127008023044231) (lf 127008023044231)) (node (lf 14967070879) (lf 7748326143371455447054) (lf 14967070879) (lf 14967070879)) (node (lf 3375385) (lf 1044950569250865202) (lf 3375385) (lf 3375385))) (node (node (lf 12819226767) (lf 9371864809538799108124) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 1157532867514368038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 9076842997451894620174) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342663) (lf 9076843028238220197958) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 13355835527) (lf 3424597) (lf 9003056054142271029322) (lf 13355835527)) (node (lf 16174686377) (lf 6863008537417445982238) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 108860308766770) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 90170288537626) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764486) (lf 3473791) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16845873339) (lf 8855364992568851546158) (lf 16845873339) (lf 16845873339)) (node (lf 14832804037) (lf 17248878696) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393817) (lf 7231871364596804927524) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12684861581) (lf 1144024264971190339) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 8043744299713359953998) (lf 2105505) (lf 2105505)) (node (lf 138003676356811) (lf 945832893065084940) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 9002920926362240368678) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786663461) (lf 5829873772398985314328) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 1157552657113350158) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105565) (lf 8560036925811680657422) (lf 2105565) (lf 2105565)) (node (lf 3260709) (lf 8560181070686570725444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006739467) (lf 3260771) (lf 14093746258) (lf 1006739467)) (node (lf 16443187381) (lf 8043681222930297585694) (lf 16443187381) (lf 16443187381)) (node (lf 14027448525) (lf 141304022384690) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 945840589646479386) (lf 16846315731) (lf 16846315731))) (node (node (lf 12080873624) (lf 878304192522305566) (lf 12080873624) (lf 12080873624)) (node (lf 12685107381) (lf 9150485880549023481910) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631495) (lf 16778535034) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979499) (lf 7748524313849688014884) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 999903581619609754) (lf 1144031966183538774) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 11953868503918762827842) (lf 9372081014206750490710) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6241820749) (lf 891789699281633292) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 135251071254566) (lf 3227907) (lf 3227907))) (node (node (lf 128105521160357) (lf 9372026936926361485336) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081278475) (lf 891801247240732698) (lf 50033081278475) (lf 50033081278475)) (node (lf 133056343867586) (lf 7748515294555805351950) (lf 133056343867586) (lf 133056343867586)) (node (lf 3162419) (lf 9076743947946906239044) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 1126034055449444460) (lf 42334217805837)) (node (lf 135802102669479) (lf 9372080983420424912926) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410953392339) (lf 945864784204152902) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 7748524308352129875994) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1777817) (lf 981891932693938220) (lf 1777817) (lf 1777817)) (node (lf 4228243487) (lf 9371909859828724056118) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 78074720927756) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 1044925280752042020) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 29140078370853) (lf 5829855753602429288464) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512367419458) (lf 882794047046451212) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6376087639) (lf 1044912086612508684) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 108858899480626) (lf 3211535) (lf 3211535))) (node (node (lf 12684992677) (lf 8043591149838238384156) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 141298250432548) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 909805197302775822) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 9002920943954426413126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 25840603766799) (lf 3539321) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 9150548923247225389096) (lf 12416639157) (lf 12416639157)) (node (lf 12544200349672429731908) (lf 17248632906) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204444672215) (lf 9224317877447106904090) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 102265185861787) (lf 963870381587324982) (lf 102265185861787) (lf 102265185861787)) (node (lf 499761) (lf 9298140900131284402234) (lf 499761) (lf 499761)) (node (lf 67626341195859) (lf 7453223273088327909388) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067245789) (lf 7748515307749944885286) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1324083581899038754) (lf 7527091316375616405520) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8486466154191170060422) (lf 738678859104550926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587343) (lf 9002704740385986658318) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 1108000964973576242) (lf 3490073) (lf 3490073))) (node (node (lf 3288719401) (lf 9150566931048665137180) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989720716) (lf 945847192018108454) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8855486620552901755048) (lf 1107963581578444814) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539273) (lf 1107994367904022598) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p34137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9bc1118301226a08ca89bc88f0f9544d63e5888f0fa94436010910ca26703ec898c8150f0b21bc3c2512f8b860d52896c4a1048944ae2fc86ba96b32d645ab8320a2530b940e75127868e128a892c11504721e44891c8790f99448631d85bea23f18dc2df511d82d6446e1638244a2330b1c10c8320a22f1e5418087550fb544562ac870aa22700840075111847606a40ba510f8c123b8a87ec32d21f944362ec819a8277053c174813a990f321c3d350fb8c1243ea885c73d1029442688287f0a20f0af488047a9811e1ea4882c86f0ec1440e19883d68f9f226c3e74379865e0de238bc7270e2d44063948549060204543ea90ff911e1e3a87ec49308d143ee002800101f61e1c3a28807079922164378884a1f30cb41cb8378a1ef078403650f583a201b2879c5c90b7d216642c889b101d2136440884ca1e3090c0bb50efa18a05fa876c83b0b6143ae3d5877190ae1dc25a1c5a9063e0c7403480b4960b1cc43978b050d8e1b343688b42a18318f48604b058e621cbc8758b010d8a2c12875c6cb0d7e2bfa874d0d306c1439e41487f48e7f1cfc00550e5802e027a871d0af0f49438684e8784966f1cd43998b36a1bf002c3a3c7490e8d1d363a687aea1bb1d343fb50db8fde0d9286cc32b2169435609380fb011e1e0c3afc8830ebd20161938407100942f60ac90bd0305434e3fa88290f5942ee85d87ee95c31cd439985e30bca2b82867c32b219d2cde2f185e5166d433e25790b586ca1174841c7ef190f220c40948058c12424a39ec86f100911c6398872f08e21b9437082930b6a16e431b863b0c7e1cf25a6c041165f0d14569c7e10e721cde39b800a956f07840bb48ff802a05a240cc15921691f0e09f8a288e7b05e4185831904ca05646198c91197632f412a822b0f821f1c39e874910da20643e184b319220cac65e87350e661cc42d285970cf6116434e8645193e2b742fd8397098d1f0e648832b19761ccc39785a50b3e128c62a847708b22b4c3388ad48f471d1485947418e9a1e8a314c33107da0d5a308c32b08b517a6844881088e311c461944758016420c0b44471990e13ec35e81590e621cbc47f85b30b721b8c14984710e661cc46488cbb0656198c332846d045a434a238c59f0b2e14bc14985b909f60564399872f19220cac5e684710b62430c851883f197a091c3a28693102e129422e4471969a0cc41498c910b6605643928611156e17a4236847108ea11dc6568c5506ae0d541f6838316e60104129822b212e1efc3e185670e721d04422878501f60b8c38a88990eb220ac2c78629193e173c2e88cbd095e31aa314c6290bcd17a619585b302b2116c40888190e721d2442288670f8e1944326822b215632b4116825517da183465e85cf02ea327c0ce85e8956f0cac0ac8ab708b620643a487c704a608aa55bc32b02b2192411487c70e92206422e8671197a17542588c6a8c230a4c648864302f2056439a87310e5e0c64189830b219e43545a38b2f0c9232b455b8611048a2a4c0e3816b15522a140bd85e115d2327c2e78264965f1cbc39a8731168e0cac0ac85a50b3e116c597881909461d243e38cad0456183c12a8b1d197a0d1c2e78b0f21af177c64f50d58656191c32290d38452241c22d50d190522062867c7350e661cc43978b451692183465650cba19616c2866c5b108b6432e41f90bf90ae205a47fcc8711fe18dc31d86df217e3242864c1fb039d42fe65d825302f20c2c18c826502b213ec85f87450f56073c0f38182a17f0cac39987310f8a205c11390bf08b543162d887a7110620ea47fcc8709f61cc439786e3052623fa84bc32b08ba08ac483c81910521f1a47fc17902b21ccc39785a50b2e0c6418582630d22094c26588ff04561f1c3a48819192211742598cbc91ff1ccc397832b120e242c47f86711931321e0bc81590e621cbc31f85250dc60a4c84b90c11866094c86290c9190e0ca485150c9a1860ca463f50c5a18a31fa863c1a3030143163048caca187056412a90a38b62428c11550c18e661cbc18c830b04c61a4284bc7310e5e18fc3718525212d42fe324864b15c942f63d390bb8e7a1f0411550b9a0de1f0285bc2270f821cf43d38180a16b095411550b3907e16c2858c7bf215f22043cc50ada156428c2d850ab845e08a284bc4fb02b231fc85590968eb722043ad50ab87b22f3463f8049195a42a61948609211d41c68388804a12f2f3402483290b660a4c27d8159195a182484b85b1107a1d043c2880501f20f2c08483df00e62dca853c7330e62125433150a58452428e41f90a190ae1f1284bccad09f618245e6804906520ccc0ac90a116e60f7c1e588050e821cfc0058013212e3152850c609179a0124194815903c22fb484d8c5507b6005484fc3cb0016201484ec86f0e7d426e1999096a13302b400b80a0a12f124c1ab50958b9e32f2594c6751651424e83b83cc901320a4404509186520f6c1e5508fa0ee0f2a846c01f001d41de83b8804a11741ec401508991021f82843c3290b61421600590838f32220439b5081802e003a83fc5b106ca41f641d907b91061fba83ccbcd18fe141464850778e8241d641e85b0a0e71324347507190de20f2837c8830f4d41b61c48c5498bb0c9c1948c5ca0d705640c1506982b60892833c15b044d115e1958456a0cb10e410685e30c55) (ReplayFast.packedGroup 6 0x1fea099c66d0b6a199a089c7350e661cc4397872515d22b8c573890b158210e427085df022626d40a5827d02662a1c104861b0eae18b2099c72f0e6a2b8c3998ae712162b042ef873115d20c7418987670c8e2aac0998ac50c3232743e187b903c91f0e39a873302de05ac30247b98e5e1cd4571873115d218643998ae712162b042ef8c9d022626d413e84e108721c9418e830b0f7218b4101820d041e2a5c5368987036e02b40fd47b982961d5e3e1885c82671cbc3998ae7022626d413e814b12162b04270873515c610e43ab804b00d601a44f38987041e2b3c3b287690e9e1d4c3c787d9106204ca3abc72f0e662b9c3988ae90ece191c5558113136a09f439a8ae312162b042ef84e1087216a42cf831d06260ffc0f2833502ba05ac1c88a6d0ffe08340d387570f711d9e397873315ce044c4da827d10b61cd4571890b1582177c27084390e622ba439285a90b3e32c4352861910f62b143a987fb07221d9c19a83fe82272434397873515c61ccc573890b1582177c270873115d21c9418e831315aa28a405d80b91556279c15c82770d4a044c43a81e50e9e05748b24a29921a1cbc3998ae70e6228a45744ad590b62434397873515c61ccc573873115d22a1c30d8cb11453191c56a485b921a1cbc39a8ae30e662b9c4858ac10bbe10e43988ae90e4a190c51485c10bf616e4332918f150e082430d82bb0c5a216c3a7888d0dfa152405e89e6a31f28a42e087330e621cd448585fb0b7219943028643121a1cbc18e831302d607948c7876780961cbc39a8ae30e662b9c4858ac10bbe138421c872504fa1a9443b87510226052c3b389e700ca261c10780aa8227012c397873515c61ccc573890b1582177c270873115d21c948ca81130c32261c0348ac49453190c486872f0e6a2b8c3998ae712162b042ef84e10e622ba42d4859f193a186c30c8a87158a28a41ff804b00d201ac4c389e7022609f413b89b515ab02ec5554a2989422436397873515c61ccc573890b1582177c3988ae9121a2b543228a2906aa44bc2e38ca094531cc43978ae90e662b9c56a86450e6a2b8c4858ac10bbe24342d4859f23362b141ff804b233e46745148cb0a33f167c2d4872f0e622ba439a8ae312162b048cd8ac507fe012c3998ae70bbe243464e8a298c362a1c034806b130e279c514827b04fa29b44da8029001d467639a87330e62170433185b90bf5466e30c833718a145fe2e3835682271cc43978ae9057a152439a8ae3087a083c0a6873315ce1c9418f811294531cc43978ae9057a152439a8ae3087a083c0a6873315ce1c9418f864509ba044e352887510ee1d3c3a8878f0ece20bc08980a90b1e038c096807722d628a2485c72f0e6a2b8c3998ae712161784536802d22fd2b7e05587670f871d443bd80da82671cc43978ae90e4a165c18f830b0a920af42c78113060204cc07187c292171cbc39a8ae30e622ba42d4859f1216186c30c8a87158a466c56f919d07fe012c034806b130e279c0a6820f0a920af456787650e9e1e3c08a519b8e5e1ccc8d08ae695bf1cbc3998ae715aa13743988ae90c8a1c94352887b0ea61ed443b87510ece1cd4571890b0c322b1430d8a870b52167c18e8313233e2b3c1ff81e506920e9c0ae8ca1034e19b40b58a6c959f012c0348987029a466a485c72f0e662b9c39a8ae30e622ba43928c9d073a0e9c8cf8acf10ba1d4443b91a112162b5432284dd0d49242e397873315ce468464e839d074e1cd4571919f159e21743a887b318a2319c1c1890b08da2b7c26b84e5136a00cc53681a7002a0d8c1a191a3a1121fb28d0c27b04fa29b401989b495bf32741ce83a70e5e1cd4571919f159e21743a888770e662b9c3928adf0d452b3e397873515c61c942d4859f0b2e18b421a842f087a2b14567898707fe02b4212519f841a083c5368031130d2b7e337872f0b4a165c64e839d18ce133c25b8adea33b1cbc39a8ae30e622ba41a38ac50c320e9c64e519b887a02aa8ccc01b001d465e15c86fca32b0af42a486a50dfa464e43a9191911e22328c7c0bb1369463632284dd0a821a948c5c481103a21d28c4c7a1230f20a43f451858eae1e028c1c2430cc946062d887e1110220e28bfc90d001d45f6189830b08e20aaa8b9c63f22e545ee1948047079145e622e91778016205c42b8742a2eb43140c151738e621cbc370852908e11ebe3d790dda1ba0d8a8b8c253217945be397857f0b590e061978380a27f44fc08a516d8b2e10928b5c30b0b2e05028b4c5c306ad44e62c79139090522662c78713113220aa8acc15122b1459e19984c8a2b315448ac51658f9608e28b1c15105860b941905161894203128a7d14f0a5d457e2e58174a2bb17140ba515b838e03fa8acc5730b59452e19684410ae645548a585ad079e13bc1ab51578b2e166419046338e6a18ca8aac54b0a9a0d5a8a9c3cf083d45463ea8300a29711048a585aca29f1194233863f0a65453619683548fa71f4c180514b872a107a8a4c32f06d6003a349c6930b721a5a8a3c5770209451631d868ea2871d5c41b51418ea221da89fc58f0f1e223c4165117a22e043a119c2d3046544f62bf8424a27705442ad806b024544e6416881d911e2072419c7551066163a3e9c7d31133226c44c513589de031276ec7830edb220c3b64ed59dba141476a4233855a)) (q (ReplayFast.packedGroup 6 0x281c03a831d0632071401284ff133a01645b946f38486172405f802902e9183630680c1018e090c03a831d0626008c03781e50ef2083639a872f0419183624a801906320c2c1318113003616942cb84c9002e0c7c0a180750c1a1de2336cc3b04a6304a306c7350e5e186459c80cf14b9083630c861f152101d639a87330e621cbc495820d0f4601d42e0800f09fe180c2fe85b90cca198c01380bd00dd13fe012806f005a170439a87330e6246742fd80bd0de5116e250917e88730094013860280eb1cd43978b190e622c7422d861b041a177403a892712521ccc58d872506320c4c1228ab30c8e09dc5f7860d033a10e4229918d1626124c62b80150cda0d1221cc7330e5e2c6c3988b1d00ea0c6418982451566191c5a7827705721e8c025820d0bba24ac39285a50b3e165c64a8439162a135c35288750e9e1e3c44684ff09462c4c2a08455022a1be458b89f70d7a045c29844ff8b860d4c1cb84b118dd10e6397820d125616942cb84a50872170c1a98397099110e6399872f16361cc458e807506320c4c1228ab30c8e3254306819d169e2fbc13b82b90e6a2c6422d861b041a177449389290e4a16942cf8c5709460054589816509ba15043cc87a10d4a1ce43a4887510ee20443f4874f0ea211741a0888d105e10e437c84ff0b1d1836397807506320c4c1228ab30e662c6c3988b1d0c8e2fbc53b81610e6a0834301838312522c6422d8c370ff617f42e18c5706821f8439c88390c1a249c2d8445b80ea1ccc3978b1b0e622c7418c831308b609143b38cb088b7116c0ce820d0e6a1ccc39785a50b2e17042fe85b90ba2173c8538c67098e32d464684af1629116e03a8be9041a1cbc493892912561ccc58d8731163a116c5898645196204cc8bf919d045a31441c180150f860d0222dcc2f00ea2fa4106872f124e24a43998b1b0e622c74236885b18a200541a287cb0fc208b4323873919621efc40885c10cca125431a8637191a32d465c845908b619d4364822a90b701d4399872f16361cc458e883f1566191c2508cb0907f0c64189912c8fab0e9c1a947cb868a1f0e8c481668f731cd439985d3036e17f23d1c0750e5e24ac3988b1d0e6a2c6418e831303ca2a2c30d800f0ef330bc18c830b0032301c127c26304a6044a11ac1f5032d083603a82350e5e24ac189831d03ca003c3998b1b0e6a2c643bc8a770bc22d2c106827b00961cc458e87250f46038c08b89f7057a445c00c8c2b06320c2c602824f04c6044a3d1c7330e5e2c6c39a8b190ef229dc2f08c2b178e1e8c602847122fa329c14c8aec8f471ccc3978b1b0e6a2c643bc8a770bc22f1c2cb831f0616007409f8b9f024e29123bcc0750e5e0c7418c81c5003224ac00742358e5e24ac3998b1b0e622c7439a8b191516186c64e85df0bc22c1c53b802d001d01d6397873316361cc458e8735163208d453b85e100ea2a2c0b9861b0b8a32721aec35d0ecb41f42d8407583c201d2379c5b90cc908d603a872f0e662c6c3988b1d046a191c3228ab3162605ac05e8072846b01d4025815d0e661cbc58d8731163a08d44c786f313ee01cc2a482bd02d62acc13b814922491bce03a872f0e622c7439a8b1900ca1bca11ac72f0e622c7439a8b19046a05ac545861b048632c211ac72f15661ccc3978b1b04ee1cc458e82b90e6a2c6421e820f029a01d4025815d0e4a165c18f830b04721f2c3a787650faa02a41808077025e050c522407582ba1ccc3978b1b0e6a2c6411a85df0bc22c1c53b8031131e01d40a687a302d62acc399872f163609dc3988b1d05721cd458c85e114ee177c58382390f961d3c3bc80331372139406d47a380ea1cbc39a8b190e622c74379ca8b0c3632c4333c5c921e101d6397873316361cd458c82350bbe2c1c2f08a770062263c3988b1d0c8e19145598b1302d62a2c03a8666846b1e8c37985f10e5e08d42e2892712521ccc58d8731163a1cd458c86030bfa0e0c2dc85cf0f861914589831906160994089885d0f72301c12a8cb48f73191430686ed0b6220e441f87390e8a1f8419f885b17ee304c24987b91801216e398872f04aa216c664485d8e621cbc6178bf30dda30fc42dc6e3055211c23e1c6f30e6a171439985fd0f861fec61b47c38e5e08d41218ab28f47070437945f18b8a1cd439985d3035a17f211ac7330e6208b437985c50e6a08d433285b90f4508d63978731163a1ccc58d82770572191c11686f30b8a0574392885b046a1f2c3a788750d4a138458381750be21f0a42dc6f30e661cbc58d8731163a191c3e187fb86320c2c2e985cf181e330c132825502251f0e39986f30b8a1cd43d1c1c10bf91bce399872f16361cc458e87351632327430d8a8b0de617240b78ca10ecf191c55946f38e5e1cd458c8731163a3274306892712521ccc58d86f31942191c3768645194e1d9c31f863b191230ac65187a30f731f1440b82270cea11623b3c7310e5e1b8c14985b1214a30aa379c7310e661bcc8c14757907216c2379c6430e5e1cc458e8c9d16d605744948733163618dc31c8ca704861bcc5598133094211b413b8c890e4a3134009834504721f843e587390e9e204443a845909ae1a923a9c5b120e20f22336d18902c9199e05e89f68c5b036c3c7888f0ef118163a9885e80eb04240e8861b00ae01d45b746038c0a16cc301420990c2) (q (ReplayFast.packedGroup 6 0x6c0a184c914ba2ce406589bf0f86128442f458989f6024408487350e5e25542cb831f0616440c0808143012e003a15dc3190616098c2eb826681230ebc39a872f01220aec5a0440d8c5a044215dc72f0e6a0c2c2cb831f027e29742b280e90e622d1c15e854902920c4c088878d0eb2208c28686bd0d920aac58140918e621cbc39a8b47057a15240a480650b52167c048840d137e1f0c0888bd10f2a089c3aa889505760ffa206c0910e5e1cd41858597063e04fc52e8731168e1ccc5a285a50b3e032c0648b39022616242068b2d08be14c426586870dc5103613e84e5057a15240a4872506320c2c32281110f1e103413345898e5e1cd41858597063e04fc52e80c901961ccc5a284e5012213ec3988b47057a15240a489510526135c596864502221e445dd8751212e120640f848081231cbc39a89550122003a26bc72f0e6a0c2c2cb831f027e29743988b4712aa1ccc5a287250b4a167c272827d0196032459c811308be132c298866f0d1a1a1c35e85bf09ae190c32384a3156a172c41f44d7857a152437c91930d4110363a7866f10ea1a82112c4a307fe089a048c72f0e6a0c2c2cb831f027e2974093806512aa0894206807507a602444cd8059002e2d4a206c3af0e6a1cbc1e7840d164d08960938109002e08943e186f3175d089639a872f12a6254407285a9063a0c7c03280b51336049c5a9805300161d0c3a287c501ce04244df80bf019208b41128b86881b1cbc39a830b0b2e0c7c09f8a5d01ca04ac0938589111622343ac874f101e20b400b87310e5e1cd45a38549029201944a989510e662d1439285a9063e0c7405a8b531702266c00884310016163c206874b09ae138486e45898e5e1cd40328731168e1ccc5a285a90b3e0c74189858903ca0ffc54882bb0ef62ad43238bef03ae2dda15dc2bd0a921c942cf85970c86171c15d886c8ef70c6418982448b131cc43978735168e0af42a48733168a1c9418c83130fc21bf455a864304890d562e58354841b0fec10680748ad3191c13b82388a8b02ec01e41158a92052408a4437967219d4089443590c21ed217fc1e102e50aee3998731092218e4331412f90f21dea096c7d70601019603280678e5e1cd443b40658e5e1ccc39a8b45025e26fc13e84e500961cc45a3831300ce0bfc15e82bb140a2a4408b913b00ca01d44cd84370261019e39787330e6a2d1409789bf04fa13940258731168e04b42c485490a8a281403a806b00ce2a444cd82070263052c56f412d802e04b205ecb2d017a2ad2096c72f0e661cd45a2812f137e13940a5804b0e4a16a42d2859f0b2e0c7c185814314ba04b42b480cb1672006c20f84c9099e2c9c31e887b0262117c2498b4107ea01d41d8843518f62e6489f820d01022814032899a826304bc398872f0e6a2d1c3998b45165a03043228117026121ee2d4859f044e429c2e383f48ad31cbc39a859706160c7c0a18a5d025e26fc2b480cb167115a639787350b2e1ccc5a2812f137e09f427287250b4a006c26484cf08a619bc2b48643092a1a848c58b2c8ad3006c2d4856922da440a2b4c72f0e6a165c185831f028629743988b470e662d142d284c908be149c596864502632f440938bae825b1cbc39a859706160c7c0a18a5d0e622d1c3998b450b5216942b2856d0ad22d045938b3906ea132420f845f0a4e0f3c59681310c8a2f440968bae90ef255400747c38e621cbc39a8b470e662d143228647165a02ec55a412f80961cd43978731168e25543998b45001e00a401587c30046005c541860309fe29744cd827b16962e7c105812f024e441c5e38117140921b629886bd0df1217e63787350e5e16942cb8c95099212c459c485d84fa1a8442dc0db107321f43bfc8350efd1fee00e800e8fd30af408a44358e6a1cbc21a842b164d1f863239196849f30dc60783190616093a306c75502961dfc06d44ff8e6a1cbc27f85df0c1913fe39a872f09fe2c32048c5a9063e0c7404880b48f87165c18f830b002e050a3dfc019001d1e8e33e87c10e73220c4364227844e1ce439987310b6e16f4331422780ea1cd4398872f0b4a165c23684950e720c8c19785b70b7625544ad861918ce32346178227098e32d4257893e8f330a64851477982ae056c5ef422782b61ccc398872f0c6a1a3c3488665094a091c1168459120e089a3b3c74300151d260ac90b68e7304c4007445b865a116a106c7350e621cbc1068739168d18362f28a828a8f17240ba44ff8bc229d205bc7330e6202e405b8132826301d4399872f0b4a165c18c830b0032006c09885b30b6a098c089869109fe19b4267854689ff1de439a87330e5e13fc30c8b4489ff006c00c87350e661cbc2d2859706320c2c131877902261a4430c866d099e1832098c01b003204c403a87350e661cbc2d2859706320c2c27f86350c72131c1358779022619b42a38619168a183633a8b388a8f1ccc398872f169219d459f44ff8e661cc433280bd0cc504c6006845b0c8601d439a87330e621cbc3068b471692281c21a81490a8e006c00b84ff150a09ec2f087490e621cbc2cb830b063e050c52f873316921c942d485a5075a2e7c6268c63161e04c41c3858f0d4a4504417474989fe1bcc398872f0e6a18345a380750e660c741898603004e01bc0f287790e73187454944ff8de60064398872f0c1a) (ReplayFast.packedGroup 6 0x14bc8b5880f0b76165c2d4876b00ee10941e985d70ba616cc2d28031031e06240e38c9f130e1e4c03283ad07da05cc3998cbd195a2dcc5f6867303ae2a3243bccbd04ae30ca018c76b00ee072c0188b43125a291c03f8990832320fc43b81cf032224a241ec83d164921de41f85d7101e20fc2dd88770322003a43bc31306160aac14985a50b2e20fc2eb84c70b521dac03b84250ba616ec0e58877136a0f4c1eb8b4301fa00c4496c083011625da43bc7330e621cbc592892d16422c8c65e8c33192233043398876907f20fc4e047918b2e16a43b58077084a173c2dd8c9f0f2e05ec3c889b50106022c1e983d7168603f44b547918e6a1ccc3c849c192fa1dac03b830b063a07ec0e782a9137f45f4605497d8b2e1694263887b18d51e4e39a87330f251f364df8c1280631cd43998a9d154a2a9c50b8081193e25f43e685df00622a6a4dac9b518d526fe5fd84af1801261e399878d130d26e62cb85a900ee10946608c6b18fe1f84203895a8fc312dc635478d8e661f8459b878c936b101c63f499d82b608aa4cdc7c1131f220c3f78361864e0d824c3c7e11616178453947cb82ae1f2a49fcc91197a302c2d2859706320c2c13584cb127d256e398872f16462c943608b1e92ab0c9c874906a8f031cc439787810d922be43608af692a312c4648493f84ba12cc56b492b8132003a494c5bb001d1e06398872f0f022bd23b5c76b1755249e0ad90a2921b3244656845d0c0e432a485c401220520fe399872f0b4a165c41f489b981622461298c32911b0c9c0ac91749117060c3a3c00b0e8e1eb23ccc15b0f3121ee185831904ca1cc46608c0b197a30cc648815904aa12bc0898add0d8621de360909690eb079c42f486d8b62002c3a3884090bf33046058cbd18662f3412a82992179208e25b8cbc901f203c4118c72901f12dc407485b8d862b92421c1e7217920fe15d84c90d2520f656386731641208e2598c608fc31cd43f047af8ce6425a336c7af0cda095c5f9480f896232623f0ca7d166e2c223e6c7350e661f323eac5bb0b72149c23540658e661cbc0328b3d0bc22a023e6caa714c6178455247c5894a41fa3e1c32706ca1b3600587ef11061cea363c6c70d9a0daa3dad0cb08b91e5e39a87330f2e2b8455e85e1157d1ebe12e866c8f2f1cd43998a6914d6177c5324795a18a06023c9cad914ce178456d479194f229ec2ef8a708f1f1cd43998aa1153e177c54c478d8bbe29fa3c0cb330d862cd23bdc8430b611dae2dd90808d931b3c364836a8ed316ec2d983528ec72a243618a8e8ec320f484347598356302a3aac15921dd1d46093808f001642743b04483829209e406d438f81b60e3c24187808cab195432f85be8e9f086c05a474581ba0312392c2d10e111bf621f91528df7111c2a685ac8c571cb431546f3889e02d236fc7310516196435b468d857a1bea343c5c30fa919162c8859507f518b62748579088216b21f2c33708660f922c4c00b21c203d221bc63906661254234436b86d6005c398872f086d15b631d86e28ad31ebc0c044ff87f60d42270c1f5039d09ee13d81a689af0fb403744838fbe1ffa1b5c7310e5e10dc398872f0e662d24032831f0b52165c185836b161e177c00d814314be120c5cf84d71382008c4ce8081084a2caa26bc1470e621cbc3998b4909c201942ef87250b4a165c13e80cb167e133c337885b0d45120e398872f0b2e0c2c00c801b0b520c7421c899d084a07ec26b436b86d6120a26bc7310e5e2cac55480831755120e398872f1656009c4ce831f0b2e0c2c0a18a5f01022eaa240c8350ed50dae2d4859706d6109221cc7350e6610e2054c20f087a02a221bc95b001d103e31a85c105f7173c2df41359136203c207410f829a02042b680a90ec61da444d88610f2e1e4c09a82fb021d1036197839906a5093e41a8794844f18d42df4225873200ea106c5c70b7d019e0338a0313ea03c44ec406780ce28ec0748b00817b17240f240b78bb207ea048c32f08320f5a03ac34707fd019e07580e714b5019639a872f12aa4664397873512aa003c39787330e6a2d140328a0500ea019c05b89bf02961c94272885d0cde16942cb83190616006413584cf086d019e03a80670032093a03ac72f0e6a01945028731168e1ccc5a286450c8e02f2032c7310e5e1cd45a382bd0a921ccc5a28227165a01d403289bf09ca0892032c07501221cc43978735168e0af42a4814900ca1ccc5a287250b52167c18e83130f8602ec55a81110f221e543a887550f9a22542b486fd02ba079410640758122019439a872f0b52167c2cb831f0616038c09f8a5d01ce03a45818b410a6614bc36f84d7137e1f0c43d849316ee315c64183f707ba01d2113c0910e621cbc39a8b47057a15243998b450e4a167c2cb831f0616191426e822701c604fc52e80e9168214cc29786bd08a61be444887510901089e39787330e6a2d1426e8731168e191404882bd0a92052403287250b52167c08887910f2a1d443aa881f112a120c37e833507ee01d411383e316ed08960a4827d0819024639787330e6a2d141128b2d09ba1cc45a386450122038c15e8549029204244aa87250222003c060878f005200ac3a78a8309fe21d413d86a4844b024439a872f0b122d0429380650b5216942cf82250e6a1cbc4aa85a50b2e0c7c185800f002e)))) (q (q (ReplayFast.packedGroup 6 0xc2c18e856d0dc2430414982a909f6149409f841d0d8e0c9c5e68c7f00922eac4da812706ca03ec3f788830f051b1e0fa801d01490c7609980310306430431e83330b7e1ccc397868f094a1a4412383270b52165c64f8cc118660c74270842517561b1c0ad8333110e2f3414c88748d8f056c1938c7f113626d402390a30faa1b241e6431d998230cc0ad832706260c2c14982ab2146226c293831c830704cc01887330e5e16942cb81830d8b18ec839436b82b6425a0c1c597026616942648c331922056c66083270e661cbc34982470306254436486c70f69060e1938cc1186632444a8815b212e428c36586c506d504ce398872f0f5e04cc0c1863f11fd060e3c08cc082671ebc1988781030604cc1eb83d309f61f14660852b0b4a165c2638327193e30cc648880f179a2eac0ad845d008a204c40b888310ae1fbc3a1836300160e0c3c6906d07da1d645b9801117d91f163e68183181504ce2cb85a9084a10043e68183180a04cc5f947af83061e0460587310e5e330463f8c3302b61a5c31f86e109f614a45e680490f9a2eac4028cac8d2f32f419387310e5e1f8464887cd175626d485a84fb0d2e41e233bc6770e661cbc41e47818b4a165c267818318161e043d786bd06260c2c3e282ab039e07d40e683330b2e16a421283d316860c7c0a08bab18662f3414c882314622bbc04089888f8b0ccc2d48597110e1f3421247af98fe226c2d48597083a30cc0ad83270f9a2eac4da80470f8a208c3d747d5864e41da3d7c32712b60d9427d87ae8f9b00c418c830b04ce1ea23d7d08b07991e062d28597098e0c9c0c18c0b192230cc65e880f02b61ebc3e6878109f624323e6c3190616099c14983311866056c01885a90b2e1ea421283d709f621dc84b47af82b6324435e87330e5e167c2cb852d18fe1e04281829316621ebc59a47a983ea00740cd47a7866216fa0c1c7a70306216c66047a783061f548b98cc088e30aa40e7418b88e233020c1cc6b107616d40bc815900621ccc397832703061a3c86084a503161b24486418b8e6620ec2da80310e5e060c3488247064e056443a8c328307062c0bc87a9039e079c0c187a70d7a2c14293885e8f53062c8be87a90a4e1f3218ec3270b6e16d488183d508d210041ec834d08da0d9418e8c548f9b20ec2db876a831731ac0bc803111221f3441d817903151f3635e85a50b3e165c263852d0f521f3244dc60b18fd062e185831904ca165c2db85b50e6a1ccc2d2866d099e327c233818b10462aec56c85df15b520ee0bc803110762246860834a90eb1e44851485b88e20aa42b6c7310e5e15b241dc7d510760ccc2d4859710b6221c840842490b71f548b98cc102f21f5401883330b7e0c2c18c82650c721ccc3988c9f197a32ec44888750d3a216c089487598d60c9c6198cbd18fe182c861483ba2fa05e423887f590ea073a3d3c32702f205642d8883b11061e9c336906a8fab1f543d481ce8307079c0c147d583ce31ac0c1c15902f219b40c187ad10521fd4185831904ca16942cb84c70e66203c56d873515b2019486b83628f9b203c3c047a982f245f4154897c8f23181c656478fa0f61f021a5c0310e661cbc2d2859706320c2c131834a8ed716942cb85b50f211a5e15486e48267304c0ad8bfb064e1cc439785a50b2e131c60087cd06ca1fbc44187c11026117422c84fb026608a414986c90dca305a099c46d0e661cc41168133181e1a743258b3a8ce70a4c85e44398f5241aa1a5c4c90d2d0c761c487ed21120cfa0c7c4b706c9062e2d485a506960eb2032c32706563182018c5bb233200c40c7818b125100c6018876b00ee16ec2d48597063a0c2c21281fb039e01944da8c0b110e45f2032c76b00ee0c2c2cb85a9084a00c42dd831f00ca1e3c4438c5d18d642540a1830b0632173c132818f0cee0d943fa88290f5a070418583190b9e09943b58077063a07ec3ea818f033a1ccc3978779087224b444d86730302302a21cc5bb0872003a3c7c30b0ed601dc18e81fb137e073a032c76b00ee0c2c18e81fb0396165c2d48425031e16ec18f8319038a01940f080b5001e00b44b5878f193d25ae39a873312d6226a4c3ca2501022612032c76b00ee01924b5cc9f12d601fc4c685df132525ae52485df147924b6526807f132d226e525807f13291e46267846a8cef1ccc39786771652044a33bc6710cee2b2a0c7c18f06e316ec3df418f8ed601dc18e830b03f6063a15dc69d0cf5063e1b8818f0baa32f20c7cc0b05760dc40e780310ed601dc2dd85a90b2e45f42128887136a063c84a8c9e8577302c1b881cf0396425415d8c3318d60c9c2ed917d02b20a4c399872f0f221a4c1c184a506c6226c85d48878a4e0f5a3eaca950e661cbc551867315410dc60e78371181619bc185831904ca1ccc39a860307061744149917d18d630cc19382550faa129444383628fab044c01885970b521dac03b84250e661f544da8ac70ce22b2a3cbc1e107fd0dc64968c0b0cde0c2c18c82650b76327c61982550f2e0dc4007492d8cde176a47fc5250dc1221e3f788830f822062438c32706ca19ec3f9883f90ae21c23c9c15711fd064642b8886831f1cd43998a611542178454f4065863e165c1858142806300c42dd9198806316942cb883f0bae131c3b580770b721cc4397831f0b3e064437186e10552) (ReplayFast.packedGroup 6 0x25ae1cc914c92b70e4c1be49518ba20e5c1be489b8ba2226a49fc25d20d524b63b680d6921b20fc3e448ffa1160f323f0c7e110e5226e1cb837e9123434422c90df067605a23b2c76502d1223e1ec846d06ad1d4e19483db0ea5220e27585f0910313ec22e487b865a170c2df4879845e419a43bc38308da453243ac67b0bca0602437c38902d119e633d86790e4e0b74402871090d316dc00748678fc216c2430c4070792217e845836490bb05a442dd08308b1215e06a87710ecd214686f88478f8e419a422c28104cd210611e81a90a8d20f62e58176907713e40624837848205da41ac32f001d20c61f983568fd31fa41be482f894a10041c0482d859e1ada415c4591053241c8334825845e208e833881fa162059a3f2c7e50eba189240bc01102c9083619686370419203e876880d8e7219ea402c83311411ff637586270c411c963c887248feb045c03947ef8b960d5a3f4c40107911f8686884588fbf0f241c183d906a51f7688583ca8fb711642f483448fb318dc87947d787321f5600d80368fa3141422e47cd880e0d923e4c67d08ba1c3427d86e8871f138c1c744ff865a13fa087c431021d1f16395885c8f7b0524880448389be120a1f2c53f07c91a36394868c8f7305243f44733850e446238ac73322550cfe192833e868b0c941a246a58e561a92351c72b0d4504460a481108e271c9c38947118e4e1c5237bc7270e210d0e192834286830c941a046a18e561a821b1c7290ded05960ab816486bf0c9c1af4169864e0d8a0b3c15702d1058e0ab8166829b055c0b140ab829a02aa06dc14b01b51be639486f887930ca41e443cb86520f2a1e3c329078d0f1619483c4879b0ca41e647b5906a1ff2005c7d100151ece3e887c88f171f443c547758fa21dd23c4c8290f111dce41487728f5f2184406479190c21ef23c6c879103d1e1e44788248ef3215c434476b90ae1e1a3aec86f10a11d46437875c8e9f220c423474b9102219a3a1c881108916c642085b08b1f20dc2c7473b9062163a39ac82f0b1d1cc6416858e8e5f20ac2c743018fb60c02392c7d90601002e3a5800a8e471cec00544598656116222ec32b08b91c86196800e8e3f056c855422982b608a20c0c159030105f60ac817c82ff05640bf4365864e0d9237ec5730df91c2e39887248e1305543a746f382aa1bca054c14d01511c1e19691688e0b0cb48aa4703865a44ba362c73122291aee143911c86a70cb41a940b582aa02d2091c15102450f4e19883d28287053c0a1413f829e04fa318c7350c6118be39a862e86a30cb41a84357865a0d5a233c33308cd1196199846488c70ccc23146b98e5a41921a7c32d069d0dfe197837e86f70cbc1bd437d865e0df2234c33308d111ae199846a87a30cc41e843d586620f5235bc7310e151ad639986ba8d0f1cbc39146778e661ae22f8c7330d6d16a639986b4827b053c09e4141829e05022cfc72f0e41165e397871e8adb1cc438444278e621c1a210c7310e090f5e3988702863f0cb43434319859a44ea0d2c1a506021f5c189c8790f650c2e180858f22861f720c6c1170209060e18087df0fb904ce0568070822705648634065884e165421040318b52165c03281830e5e044c31e87310dc2149420e803121820c2c099831f0ada0aa409f86c7066616fc2cf85c307ea0c4c20783190b8a09146198c7f17562fb46568c55197608bc4da83d683071ccc08980310e5e019431e8691066616a42cb8313061617c433b8183084a221c15581cf031a003a34bc0450ea117c60898677026617c4032863d066600c420785bf0b86167c2d483f506260c641228731198230cc63f8bed195a315465d822f07b61bb4558467780ca044c01890c08b4b01241a5c3db2151044e032811322e61cbc398863f0dc2149460580310b2e169418c830b099e099c3d4834a8cdb011c40243d787b62aba1a5c5970b5210941eb411380ca0ccc3df8c6b02260194189830b0696149c15587f48ad3079c0e7434b98160564336832700ca0ccc09980310e6a1ccc3b585fb0bfa0e0c0ce88230ad109961938742822716a42cb841d064e0194199813300620d2c5d589b51982226c0898265094a11841b285bf0fde1714441877921d909962d48597083a0c2c18c834b04ca0f5e5d589b50cee32f2089c30b06320994336873102262b343608ac886970194115c3332101019601887330e5e16942cb834b0d8a0194635418b87da0792032c697066204cc0c585f10ef2019439a87330b52165c6198c91101e08ac21283d709f6117440988830fde0d8c1c181b70c0508ae01887a909c2091c1499097045613ec3e091031106100486d469783161a5c1a5418b98d60d2c35e8065026600c439a87330e621cbc605815903160aa437185b50bf617f41c1819d101e19b42b4434b869631aa3a1c1590ad10d2e3a1834b026600c4399872f0b4a165c264868f0b6a1ee23c1c15b048e08aa1a5c34b0e871d0c3c1878d198204cc2f883310b2e16a421283d709f61e443bc80651922203c3da478d8b3e165c29685a5098e32f44dc8baa8f07165c2d284c710f51e060fa801d036e065a3a1c7430eb30cc484047438f9a167c2cb852d1982324463f8503127d04ce0998c6a8d930a4c18ec1d10399060e19987fa8267060c09987330e5e00c431e868f094a1cc418f85a90b2e)) (q (ReplayFast.packedGroup 6 0xd12452c15b02b200645f843f7809605540a885ab0b420cc445288a707ee01644544bdd83ea0272027c1d1029e05440278b85007e01145ae8bb903c2456c5ee4c2d8bd218425eecc2d008a2ee42388c3d0c0e2f740aa8151008e308c01f8b5d09ae306400380090002054c03783d90eae42bc844816516ee2c860ce83830079013e64e8155029e05440e3804f19420f6407f8b21177243dc0208b5c809f071c0aa814f02a210040278b2121ee2d7402080431772308c0818527083213ec6138c1d12bb12c486c404f83ea071c2d38599062e05540a781510612054c1ec8c9f1846106460e8ca316ba0104028804f177225744b18b43184e098c26484b10192278a651c15502a201ba64fc14f02a2327a650c15502a20f4c611806f00862d72590c155029e2c8420090e496432f740aa8153193a079c0fa81c717e22c843cd907b20de05fc594819d185200f41c1839d06c23072590c1d102aa053c0a88b21183a007c04f84191846327e02480ff17712c865f8815502a62c840ce81a3185200f41c183a706c230643f6908916ed32760aa814f002e027264cc15b02ae2f7264ac15102a603024ddc155029e054c4dd8961010226b2648c5d906f93236226862e991315f409e4c8381ae0d943ba87f698ff139c63dc5790b5931ce174857701fa04fa637c60b0a120f32635c32921251d1e0ac82530e8d319e10a81ca98c71a0c5334acb89d619da2c6c5870b16163436182d915951c5614787148c8f09dc32386a098c30b3c2b64c5d823e02fa27cc4f90d69315e1d1860098ab16ec2db85fc98a314941ea4c4d83960b9c0e64aa38a9a154c234403180622a8a538c03114e128f60188a3c8df700c437d462d806218b261fc031229530ee01891588e6700c43994c378062458a2d6c0310b590c86018832086bf12bc1af4c33824e095c5124c2f87b230ae20083d2982f0cc48464c13833a05f2607c293039d302e1989198980f0cc48894c058662003a600cb9914b12fee07489f297ef00fc86f486b8ca61844868886a97e71ecc1144bef868646240b14bed88020d825f4c3ed063d2f7e0ce8174913315bc171889897a31dc40684bcd88ee1f6a41ac835068926964e780c913492f1e4e380cb1341284e2948100941b270c50980eb14192f16056803697770ee44364bab85520732127c72107e9044644a824f022120d60ab91808f2b05643ca4031975620d40184bafa1a218425d5c01b00612e7e1299066932b0a4c4ca4b9995fe039c5004b8f8a0a18425c3c04907992e0683b83c496ef00541a04b7388ee0d0a5b7d0b316d742848334b67803621a25b2d0af02cd2d4e0f381ca969f045c0634b4b824a079c0524b49824e011407d8edd01ad2d1e8578792968b011486a4b438a4e0f525a0c3ff022e040259fc375001d2cf61f683d2967712542334b398c121d8259bc4a506bd0d76338835c966b18fc2df480f84ae203a599c63b09952cc600c81ab00752cb600d837c942f285c3124b2b802a0d12594c1a302fd2c9e0d5817294c300545304b258bd211624c7c98f04512c8e194908e952306745484b218002059258fc3d90681216e42d8364963b22048814b1ba312059a414c459045e20a258cc19d15f12c5e0ce81d115f12c5613381989627064436c4b0f808a437a586c32f23312c2e00d837e961346041a14b07a3221cc2582c50308b92c0e0ac90749603094c4934af9802a05924c7c9070c21200e3cd906f03011d1e3a3818087930f244c7880295ef06ac576460d8c1a0c02577c01507122982576c019032d2ba6009838906822b9e8d1836095cb0a1433b42c982460b240624ae3839e0f4c04d814095c3085c318414185e6050256fc5c7092e2b761ca914c95b72e2c5c785ac95ab18fc294846895a712cc22e4acf895e0d92566c78f20cd2b2e37c919122a12b262598458958b0f6c1a283cb158311b427d8468957f091c0cc4abd84aa060255ac63f21f92ace12e818095631294557c46d08cd2aae252846d08c52aa62948a04954f095c4ce4aa58666003a551c2c704220c8253ac32914e929a637486e30a9e29a2550cb6716ca0c8254fcbc517860c8254ec69d0bd92a6e23b8652953309548334a978d3a193a54ac3df07b63412549c21d0c612a461168174951f0954543c181033a2a1a546c1c102e92a2e41f87aa950f27040ba4a838ba62a0a4bec4b312f92a162578168950706b40cb47d38fa61c42417c82f0fa12a0611e854694ff11b453ec4fb0c2129ee225870894f30e9c3814a7787b60d1253ac73f13ee1cf43f44a73a1421d9a538c63f08d2119c25c8a3c94db42140b24a6b8dd21b8416286b694d30b2c35b4a67850a17c2532c63f08d2119c1a8851b1489298e31f846694c30d048c481648fbf101c3ef426d87b20d42134c26d060a09a23efc7df06c112a61c384a902d1297e0f3906a94bb12448a64a5b891e11a2526c5c709220d5a3f4c3830fd1292e27d84a5140929262498702948b13a42674a3d8a22146c2d64a3b8dce1adc1818686945309740894a17909a1d5a503c49108cd281631f846a940708fc33449f795a60d024fac40713cf439c1b249d9804220d24e0c22d20cd1d861e4873d0ec126fe22486309373110c31849b5879a265e8858610932b42844ce49938be2180a4c8c637131b17042df498984ae21e24bec25d01ad) (q (ReplayFast.packedGroup 6 0x5540a884d709460c4418b815321ee463e12280c297df00048774b598dda21aa4c1c3d307b2463c2e7814f02a200048d091ab13062dd45ac80ff05260dac4ce84a50f8e0de48c38383072e0d045af4b59862e0c4418d8309048e094c5ad802111ca25440cc838316be06740d6847717de2d624c1c5a70b3216ac2d08001007e2eb44c1824704a62e0c01088e512a206641c18adb033a06b423b8b7f17df08bc5f74983807e2eb422985a70b320c5c0aa814f02a216ac2d0830902a6469c252838106f200841cb826315b6128c5e38477009a260a8d3c14f02a2001c8d79096a31f114c2d38599029e05448c786c7235646b426491b30962117440d87b3236205540a7815102a6469a8d9d1ad16a2114c2d3859902aa053c0a984b1099211744dd881b0f6646cc4b080c900fa291a8d9c14f02a246c68d7899ca35b2d8401f8b90a31f05540a78151231e2d845fc8c1d007e2e4405181e701fe0a4c8b8518f88a6169c2cc8155029e05440a9918f16b62fc407f84c9052612c48d3836aa31f053c0a8918f235a46be14980fea35b46ac4bac4b104a60daa03dc155029e0214044807b12e946ae5ae803f170946a61c1819d0c01463e22985a70b3205540a7815102a6028c0f380ff0992463c258845d102641bc83591a7934a01344b051a58b56168443d83fea1cb05540a790e4a34705540a98034a34305540a7919f803e106404f519d930a01344f14987930e2b1a8c9c01b0b4e05542d58153075a460c01e4c8f991e464c8ce8045174d467612785271795464e3ac824ea1c7438c0b2518d862e0c4418d83091542149c5aa4be582aa0544036424f849e05540a78151231a2e5401f804516c62f0487b8be501fe0a4c611815502a2054c03681d12326466e11680bea327000440f8228a31b093c0238ba6849f093c2cc8155029e05442d5918d083a028c36381e700de466c8c98bfca337053c0a8804300922d548c780fea31b093c0aa814f02a2007c04e88a503ce466c021804919462d6c5aa80ff05264632127c0170b561684127519b83ce053c0a88bfd2336464e5b18041178203fc1499192a3370c5c0aa81510636054c87b8035006e0e740e251978d4e19928c7c29302aa05440f381c700da463a8cac63d0b7d464e8b88c22a31f2d6c8c6d17116b946261298607124d2e0600380090c162e0250bc6ed142d460e18b831b003207128bfc2bd0df145f62e086a70c0129ce539899ca2eb11b4061517388da45b611680c2a2d70a0c0cc5169850e09fc0cc483783be20da8b2c50708b9458e1ce8b2ca2b700d401d844f0e1125864bb80c912c1456620387c2a2ab084c10b8c5489a3083c21e862a899b13442c984cca2a70cb419785950b260eb28a5c27d0d4122468738890a287160c0a1513f8a0e18423b4c3ed0ed144ee27784e706fd17a622c85e9068544be20c83d2a257175c890512589d616a288cc4b108b1422e23680c0994315cc2124a83822e03fa456c1ab003217142e98a8302ea2c9c0cc82ed04fe00c2379cca1211644940f781f522320fdc4569117039a07841fec0190de60a2414183fd02e92cc60f081cc8de700d43798b30a25336cc7b784071ec1449645681ce993f153c2b648ada1160fdc64f81ef03e6071c89288ad06414496650908b0352447611d8170993f422c00c8c9ea223172c8884c9f9942422c64f81cb211632841fb81df03b60c8417291190032064a88ccca10356422a88bc1cd039e077c0ed81f3064132460f08c90a22b110c31751138b8a441e2e79120a20343842cf50f38b92089a648c1cb039a313464850c18ab24302878c389068143be23b88a6a1d316441ff50e185ea0bac0e750dd89ea13c41aa50db85da44a286bc2f50afd435637290cb8dd218dc35b50c78b964272860cc61212615b285ad0b507a542ee2b885ad09d2139c1aa50b78c5a15e41aa84e70b5942d62e587ef07aa0d4c27785730a9611042d650b187a6440c1be838120db15c48365087989a07ea648c1e105fe32448438176936b140c4da4b07960e1be2855c5030c2142760e681cb02e605dc77c82bf2139421e15f9086a14f0aa408250a5839a072c84ec2e7210f084c1904ef982ee0a1c0b94ef784763bce0de81749923078417f828702ed22b665081df115a20da472c021192122ee0d5909c915b21a465085c902b605640ef9079039a0b0c15f82c5053e05c40c38ef31df23bdc376802511ca22ec87b90871159428e2a985ac98bb090462e509d82e60b1c0ba509580420e02849c2c50399423e0ef81ca87fb16cc0cc43f987fa16741fc508b82b6056477a508780ae340a842c2c3039941fe348869909d61ad22bfc57f0d0d41f600c81b3032541e60e782c1039541de2bf859ea0e70a7408c80fe88a306dc576422188a208843185071a20600841e98c9120db13a437d50658552041a76ec29f039933261f583950b5933062ec80211981330e0e582e50502329a660c1970502073c1728cad995a073a65ec57d028532ee2c08142997315dc0a14cb585d2050a658c1e3039932b60e58ca784320b041904ca182b6055c7594c9f835244442d98196993b44a40c94c9983b6072a5eec01d17b930b61b3841e915305540a98019035600d2452c155029e2f721fbc3f7065a22921fbc3f7193205540a8815b21ee2d721fbc3f7114b229400748a7985a) (ReplayFast.packedGroup 6 0x16ac33785f90bba1a8c43f8183040f081c10789dd152627f22fcc66f06ba32dc394815102aa25a40a285ab063618cc65289fd041e178430d818313b6277443f86a10c8e190c35d89de8a830acc39486eb029e05444e882d702aa25a41fb835d0b4e0c5c0a285ab06361c5c37280670bf218cc33b86b513fa19bc321820f0dee2274451919103061be413a854113be19744fc45f986ba05440a789d102aa054c3b188050bf200d2402c15502a600da3b1c017024e2eca38bc6eb0b4e166418b83090e2e165c2f886370dcd1c5e0a7815113a20fdc34080c913c90d762cc83090d7a167c1ae46cf82aa053c4b8820f14691afe0a78151146e03a44f84671829e05445fd44d3829e05440a989a301d226a2218c0e70a9229621fbc14f02a2054c4d780e7134d0d762d083110d7a15b40aa814f02a216ac03386cf233a262c1ae8207041e1d8c5498afa86bb05444f685a106221af42b68aff0a920af40a78a330ade0b8c0a989b702aa262c39381450b560c6c26983010306228c43f87170cde201457d86330bba0d7457e85f315d610ec271830a86bb05444f685a106221af42b68aff0a921afc0a78a330ade054c4db81551316244439383f7028a19c42728af510661a9421d84310dda2bac1ae8af106ce3192402c145030621940a989b702aa262c2d38317087a134418585dd09ca19dc57e44d3829e28cc2b782e302a626dc0aa898b0e4e169c18b814504f209c413e827514de2ae457e8aad0bea2bec21e8c010cee32a4337868315e61c5c57a84d3100930062ee85f90c562bac43184e3106517d62d5831b0bea18ca367c14f02a21b3c3618c00a33b053c0a886c117f72fec51c519398961fdc1b0518f8422079286ac571099143360a581470962034a84dc78501ed1d9619383890ec9425e2a8812299530a2c32e86b4991f01140054c7f892e12742d64c4b82b2002a5e3c37f08820e0230ac6150ca52e7609380d096eb0f5421f910295b715341fd474f8e9e1e6a56cc5cb2135294e1cc8b0a937b202c1e649ab845a268623680c6910f0cc4443498783ee07c4190498382ce1b241144981887e18fc551863f140a31fc234497f86820ecc1b04355865a0d5241ac3251069257e2e7887a902f15641eb47d586060a9487090d4849f0cac86642038ba20e5c2e185fe800f001c12740a39026206c83780798f66043a028c1d7102d013e27d840112b9001e003804f0802323c27d895c800f001c0288079180e46b203cc155029e2f72028c04f079e328a003c04f079e05540a88203225e01e402783cf225e0c6c18481fb191e0c5c0aa814f02a2054c00384fb1946073c8d5829304c6028c5a88253212e1f545e380cb00a201344b947d582a2054c4d880511341080e02783cf19462fe402783cf191e0c5c0aa814f02a20c240a9800709f62d840208bbf183a03fc149826304a6425c5e38051009a25fa03ec07d007e01145aa407d96a201045be4079970600fc0378b5a809f43941e983d9009e05540a8800100f22e7401f8b6909ae312c03e807b068901e603c8ba6821f41ac4ce80e583ce303a03cc07902aa054426b80a3807e2dc203ec7e7217e323c27d861100f711b464a407987a60f64647814f02a2054c00084fb00f201f401f804516be2d548d580a300f60d02051c15502a60e0c1c487d516c101f61e983d90b4e16640aa85ab0b42054c0008b5115b601045be91ab00fa0d041c183890faa46b203ec14f02a2054c03dc7eb0fce1ecc85f861108da030c07f822d052608a203cc3d307b2013c2d3859902aa05442d585a102a643dc03d8adb16fe01f403c8a61033a464c01a407d82aa054487a407b995201140aa815121ee013c1e983d9000e0024000807b0eae4224629834100f30e0c03c407b8c0e2f2c2958cbe80f305540a99193006d013e64784530b4e166400484fb1306028c0258079099601f402785d30ba212cc22e881320f61db4837807b031e2b1c12e8bf880f716ac18d8631096601ec0aa8151181224fc12e897d040626144f180e5021d01ee0a7815315b2294c06489bc809f0cc44c1807b0b32323c22984fb014601e42d089910a6205540a781510966117440d87b300da03fc1498aa7009d09ae259836a80fb0c5c184826680f3114c8728bb10b4e166418b8155029e0c240a984cb04ce09ac03c896f00fa2584066895e80f305540a7815300f2033c4b0496f829e054c4d580cd148d09ae0aa814f04d6260403c8a2284d705540a7807d010e25ba051d0e5191e114c2d38599062e05540a78309014600fc5bc8b5d0996099c2598257130d028e6478b51170a2ec422985a70b320c5c0aa81510612132c13384b304ae467203dc155029e09ac0f3807b01462e9a135cc8f1306463c1e983d908a6169c2cc84fb099609ac2e891a106f246948d8839716ea2fbc5af426b89f6323c4c1918f234e09aa8d8cc8f08a6010401f8b7d0a5619028d3c15502a600640db803484d705540a9826b21ca12c422e881320f641bc0b48383007a06740bf8b5b007e2e0a135c309062e09ac22985a70b32131c0aa815116c231c45fc84b304ba46728c7c15502a2135c87b918e93070cc464784530b4e05442d08153081e173c4c1887b094603028c7c5a10622323c22985a709460c5c0a88153231d260e27d8c8f0b421664229863b0a62260c22985a70b42))))) (q (q (q (ReplayFast.packedGroup 6 0x462c51740758156053c07480a902a2061403a810d0abe158c51882af00cd02ae0a780e9117e054418885ab0b420c6c39687270e5228d40338a390c660d8c35b4075829e03a40a889c90152134c2d3831709be13642718a2f146228ac157806703061b3c03a80ab0cee1ad465486830cae286c50f8671057209d416e87bc8157060c367814f146a06140aa89710bba02ac24088630c5501d60a7815512e205444e485ab0b42012c02c80751459060e2d5831b030506160a7815512e216ac18d843d087628d451581838be618ca086c0a9029e054407489c90a7a134c0a288330e62163c44a87b721fe46140868a350bea282408ac27901b50436054814f02a203a44e4853d02aa25c4269835d0b4e0c5c18885a10c4e083c0c186430d6e1ad42f886710bba173c34686190c3628b45068185145e04340a7815113920af40c4804b0229062618885ab0b420c6c0f283ff0b8a05ac1a385fe830b053c0a889c906220c6c32587b91436012c0f2815d02d6282413c81a68307053c0a889c9062216848bf8a390d6e1964086ca1b04ea036a074c0e90b420c442fc80e906ba042e3728cbe81d3054405480e90b560c6c085863113dd042e05480e90b32054418486870b3e19bc31d810d0d7e060c08586890d1627ac06789e0830702a426984e504fa05540a880e912ce10f43968565028a0c442d0883310fa1a8432186b70dcd04360a880e909a617dc06489e08217054445b83110b4214ec29c89f313d2195435b40a9830616ac18d818902a6060c4db818515fa139413e820b02a227b40aa898b029e28cc0a2820f087a0434054810b026104360a78129146502a6095843d041e0c2c180810d0902049c05441858416060c0a989b702a227b40aa898b029e28cc1ae85a7062e051418885a1056e061413c827104ea29bc55c8aad0bea17dc57d8067087a15bc13d86b70be21c545cc866f15d61524271889884f7054c4db815113da053c51981450c86197432c8af31732150c26f8b068417060c2d5831b0e5a06263188afa830b060c16982b7030a054c4db815113da05544c5814f14660d742d38317028a0c442d0831b0602454409684810efe082c8c8831315d609ec537848315e6062435b86b5173217742f985490d1a069c57d815d087a186c0558a890096079213dc18305a60adc0c2815513160d742fa827b087a2bea169c14f1466054417182db00ce17dc55c42b782a2060c4f6814f14660c442d082b7057a2ab43028b9884f7054c4db815113da053c51985a7028a0c048a8919104162bac38a818915e6150c26f812b0615082e3bf84e301b5062632186571732152437c418582aa262c105820f14de17d457d418386ba05540a7814502a20fdc0c480e7056225e40c285850b16161c26f84d909c613945278a51147e295c13d82af00ce0b4c16b81830416083c505854114a90b5e2d3814f04f209d45058a1d0cba1c52169c5a7062e053c45188970e2619bc2f886430cae1832157c599061219fc343427b829e054416982d9144e17dc0334185829e0624073815512f20ac41fb814502a20614505820b04f20b5c033864714aa1cb421e82af05a6289c2fb8a570bc204c413c820b029e0544188831b0096015c50680db03ca1df40ae843504f50abe13c82ae85af0fdc13c8155029e039c4bc82b1028a1c9c16c82ae830b053c0c480e702aa25e41fb835d028a054418885a105ae061417e827104fa09d45138a57143a17d452a843d0bee019c268866f0d0629442b38713114220cc21886058cb21ada268c14f01ce05544bc82b10b4e0c5c36f867714ce10c452c85dd0c861be4449860509a117de2cc83090d021a1a0c2c18901ce053c46181510bee0b5416982d91432289c03381850deb166418486f4830b06142cc83170622168418d83090ada1adc1b181c50d0e1a2c3ec46f58d0e1c5c2cf45f78312039c0aa814f12f216ac18d85f7041e18c452a460d8df229622fbc1450312039c16b82b1025a04bc06d83f68a8316ac18d85f70c650b5e0a7872d0e5629542fa8a56840f05440a991748313054418885a102a6081c50086b70312196432b80c2855f082c30641898b420c440a88207140215b435b8637029e274416b88b907ee16ac18d89ff0a8218cc4fe86f50dee0abc156829513ba277c33085bf0312276c2f08c2883130c5c18d816b038a06240e746f782a205544b4820f09ca09f439586430b320514184818310fe1bda37ac151040e28042d083110bf3432c2b645978c6e1ba22a0c1510b420c442b686b70c6e22e437483638b320c242078686840f053c0a889d105ae05544b483f70b560acc2a089ff04fa13942cb83630bba081c37586e509ca09f43948599028a0c240c1887f0bf10d8e375827d09ca165c372872902a205544b48599028a16ac18d83090c6627f4107818310fe0d8c2fcc5f90d450d8e44b86eb0dca0d7437a83630d3a32cc38bc63b0dcd1bd60a8831b0b5618cc4fe887f02aa25a421e84e50e52053c4e881450dea04ac2c746f589ca166418486f50def452c2fcc66f0d0d165e394815102aa25a40a789d106ba16640a285ab06360c2465b85f90b2e019c2b786f70bba18cc4fe820f0fa51bde0a7815113a215bc394815512d2051432389fd041e10f40c1830b10fe1bd435246478b560c6c31845f98e5205440aa8969028a) (ReplayFast.packedGroup 6 0x85c301498f8a9e0f5a4c5c70d0d21260611788928c8f191c30849798a0a0f2a45bc7a10f8e224e4498162912f16d42d986950d2213b42bd84c890d70f641ea84fb0c2221ac408861f16c9224e0ce8abf20cd195e8818b75227a195a41cc4b11ba11b160db803a8c2f0a3c35a43e19072036a118c6470689081e11882070c560f8432c8da10c2e00540ab846d0b6a119c26188b7018a03642da846d064a055c8598467094a1dc412e80d48c2f185c32cc9711bc1185e0ab846d064a16d46f08dd308ce2d3c2d88469094a35f4873880909f605a4024833707950f8631582070b6a36146c481590c2e3632103c20708da363c31583e10b6e16d423380c7001e12fc25c812106ea224c2d643e187c21834192815708da081c2da8dd308ce16c423480c5094a439c287851909da0d942d68401112518ae70184771bd908c61188d8f1bc21ca46fd42318c56363c118864d9bf6181c70385250d8908c611885b5174e225a118c23107c2183670384b58c0e37ea1f0c5b50cb214948818b75227908c600a8157064a2ea45d28e031ba642cc2d885850ef2439c8c3860d07b20d0c26a835b18a210cc1c48e071bf6063c25a865307c21bb441982310c9a21f435148978b0a0f641ea83d30a1e146420885ad0972225a37ac1590de918ae3158d8f114237843ef89718c1237ea4b4c4af0be9259e28a83d48c57363c5b3862a8d8b1a0470185b507aa0f643628b2b0dce1fac14987b30e3e36ca488d10316ea195c38c84249187128c27980be8c57374c00a862b1bd922fe2a5855307a90f161ed83c4913b068c44e48b9915a206c3e848b788da0c947048de51b4a11dc6f88467018a031c25280d9022e3604024885704a636da45ac0dd007522b6024800a9143376c3948dea913b09740c08a8b057522661178a98912f1224233489589f60f52449c3e907a5224687390d110ff0d94433c40116392196573834290c300540ab832508b20edc4089089165520d60e88b52901f100424048058a4a31444c091028c1b439c8c3860c8fcf152c2d647df802a055c19285851776093a3e9cc8708b11f2e6f187291bf91a8635090668f8b006c1ce837e8f7b1db406a47b98a0a012484f43b9877218423bec22f173d1d8e4cb83ca8ea70aa4374472b834608bc0b147298c120f6c2c2471784a617e235fc015064a08bc35f4615868a1fac3f387410ef218540b34653802a055c19290b30ef616143bc87410ca6187c0b3461787b611b423480c709f6045c85480491ad90eee29e877a876f0edc1dd86048c27005430b861302ce2a6c3bc879e8e2b36146c481591b1a0c9430483db0b62461c1a2833f0002162c1ad88908e270e24584470b8e16182c3038dde8e17379c3048e008df3140c305824e8def37643038dd08deb1dec12986df8e9a249c367c0e520d51afe0b381d1039a0a4c2c646a1848e1a52346c1cd0d17313415546578b6a195c1ea46859b72181c6d84683802a18aa340c1e31db919fe14c850706d519de1f785ac8ce314c40334661845e197e14c8507131d197683691028cb31494628865787de29aa32ac24f0b0a191e27d83d907a918ae25884591026204483d90890c1b0d1461783648c0b45dc30845ff808e1f7a2fcc15b16dd17de0ad880e8beb0cac43345f3864a27da2f8c15b22f1163e02391588b1b055c856458b8c121d4a1c7c14b071d161e0ad8c8e87fb06ac1fe4585802a20d22bfc32d217515be19690b68acf41c42414565872633222b1c04710c1157e19287ca8a87052c3e245418c72281a29ec327189514de0f98c9c8a6b330488644f98b86315a26fc1ef1931063e193818e855f1394157410b8b9e042a074c5cf01d113662a4917e846b007411a44d38b8e12848a644d1809231ba112c01b0449120e2ec9094890317448b1443585ee450a218c8a911590fde14884f886c70cb486e435d89d6318a189c55918c10bf62e5835285c7157438542db89f6129423542d987122dda16bc307062a098a169c5370b2214d215cc4b702d10ade2d983e706a60ace22083d2855f09f435141838876060a13dd0b9030109e63a5865284170eb401b41898bae16fa0c2c6e70dca18ec2bf41458c7a130c235410d838205ca085c5c10d4e17ea074c5c10d4e17f2066c31d00e902ae5c08b228153068c57740758c0e285a033c14f02a2040c5e5814f02a202a403a80f101d6054c4cf85990612019c05586870d121a2c4e780cd138d019e1ae83110b42019c35b810b0b420c4435b86f480cf03a40a880a900ea03c40aa814f01d6258c32389d3087a083c3968153133e0d740a28643021a275c29d82b30df2225441984df09b213944e689cf13aa197415789c500ce09d42c6410d82a202a403a80f1029e03ac45a83110b4215b431b810d0cc216fa086c0a900ea03c40758151029e22d40a98655018503a6054807501e205440a780eb116a054c2cc83110b420c242af8563139e019c343859f0d0a1a242df86e70d6e197c33080c280eb05540a785ab063603a44b88075087a18c451a407580ea02ae1ae83110b4217e408540758152134c03a86bf09ca09f4055814f02a203a44e4853d028a04340c1c58f230a036a086c0a900ea1afc0a7815101d2272429e84d30abe140451884e5029e22fc2cc83110b420c24343859f0cde1a2434286e70b7e1adc321865f2296)) (q (ReplayFast.packedGroup 6 0x85c3e25109808a36a287fc325165d169628285a4a1c703ec067899ca1bb1dac07d50d983c22cc4129884383960a4c42147e18966095c3f082ba8c2b440c30a83d4a197049c85dd1330c2142e68c390d10c8f191c1a250b7883246848584b25864a011459250ada30e434484fc64716554256077845ca1233b042e08ec6a1073fcc2e09002a0e32bfc06150518d92267279cc69505e241da768c3cf11ca41b42414e09a1b6438434c47dd8c121f726cec0490a0a18248484979809225e26c9c8ad103632623eec3db0fb926f60248407147e26f26c6c2850d69362e84c809d039e1604664c2e9027d04ee2da813a998710d44d386e894db068c5364bcd89622f3247fc40711fe1f32660c4b1064e21b42d890e721a20efe4f583bf08b932a681685c120391cbe15281ce826b04d43974ca5877a1172537ca6f0b8e170c8284c9d925a267264cc4b10fa1321e193871698f70c9c20386968277269c09d84350dd1208606b80f113390826104882098df11dc2fa4c618712241a62bcc6118ad318e79685c11e7131862e285c920a1315e77285c11dbd312e80d85c51da12e965d290388d9b0c9c36689069857406c2e090268fbb012428287dd185311dc5c74aef864e2bba5f6cbed21313006258815b064e094c03c810f10361dcc86f845d01de035a03cc74d00f12c1e0938b0697f701146784bbb9f0617047c64ba98b0204fa5d3ce810b823a325d2c5c120812e8673a85c11cf52e7e6ac85c11aa52e661f181d700c5260e86f89829703068c8718b2896df11dc88c4b4d87c62d325b5c041001527860ad832713c12d96483908322312d66258847710b9295e52b863384a6043e3d687c7021d087610e8632964b056c53ecb2f00160f6440d8a7d07a92c7e1f190f0963b010486f4b1b8efa42e45194b15a172419a3c4c0fb0f121f1a587c52522052c2625b825719052c1e25b80d695ff03640684afd8f5a41aa36fc6df0ef52bee149892695eb08bc4c14af3845e1952315c22f0c552bc6295910295df46048784aeb9006058a573c04510d92ae637584b4955b0f64615836093071e843e3898295370d8461782d88f33181c3cc4a35808a27ac0938a3495130c9c5874a6f9f9a17047e14a678c0e3f52530c1a30f421eb452fc165106a2ca252cc1e7127d224644887ac9467068c5194a578962224250cc811103642bc50c4a4f84a6293a496c92d0f812956875897c94a327ac06b808b20d5293e06b87710eda1fcc409887e947f0c9c6474a39837a4472440c389120e1fcc85f87ed211212c41a083d911020f5251bc3d507122c7a51ad109011928ce12981809463036406a4a2f964a2caa12fc25f033528b606980d704e2036a515c327008a002c513c7f7103621fa50fc25504c9281e2588a07120d287645285b303ea1ea411a8cc309c1286e3a08a198f66260a309c477045e184a50bc4770b09283677186071dd5188e01a8383033a2982185c30b0c450dae409836b14171db4504c0ed01ad281e841845c940312644fe49ff8532181c2c648898f6622224fec3a506a122e62588327117127e623b86058a0a012430249f78962141486c49f38b22167420e49f187122b9c16c49ef8c0e40fa4f6c6071ff527ae258836493d312c442d4231a30e08c24f2c2f3027d27868bb911893bf1414456881b08ad27761c490af21121d0c57c82d90c3a17aa483c4b102d122862c8859b099121ae0ee81cc86bb0c848ab85a70991085e0108481036e2bb40cc835d042d03365b380cc8fbf045c06047cb8cee16b420883d28e2b378c23b8dda8c9b368c23b8d9c8c2b105c33b40cd936e033223dc42507a511e61e985730a610b762818b58840f0b1c15f81cc819b081c30a864d1ba6380c6d080cd0cb2363c16e801502b208b41928757215e059c0e881cb189a1a04122831503f50b7600a847b08f205642da846d08d213ec23384a5045a0c94385875721661dec2d890af03221d34873816702c605a40e8819f03420e1416e46ef88960fd216ec3650e1607340e5829303ce41ac16e8e068db31bb436b44b582ce1894185c75d0f3903362da846d08ce129423484fb0a4a0334236830b096a16d423485251c0d0c2e11685b508d2149c292801502ae0c943ab90af02ce07440e68c4d057e0aaa16ec6d90dae1bb4393856b05ba1bbc5d0830a819b36146c88d871b2636340ac83250c0e1bb485985b10322439c36b816905260cdc066464d8c2a081c6c7822d0c9918ae12986548c2b18ac30a4655a0ce208c3e081d10ca741bc52f81ca8c2b081c30a871511421f2c11686130fbd18561038d8f0caa37b2309c0150ca6184c30a465582ae08b432a86831baa374400a886b0c29218654c8839920e11623efcddf0fbe20e443047159b161c546c349db96362caa4ebc12100e527563fb81689337266c11449d3823e078c03649d18c120f6c3dc49cd9baa11dc6e641b1860e0c540d88b1493930bd434849c785ca0c8233bc3e90ced109e2da85b3084d1b6e34e85f6858b1b6c1624427897244ec23342c5858a109a103c9b7040d27168818b7518f526de2db87be93530c8412f89a8935f00640cc49a9836606624d3c577027919366fd8e030e52194c3268de082870bcc0a149a382a6054405f421786ce085c1b389b90c0506560ce824703291e7e0b18b6b0f3d267e17a859e842f) (q (ReplayFast.packedGroup 6 0x1bac123898b0da932a614c8fdf197e11dc89f865f103608b43d9899d22ba094c0d68f068cc30a6489f90cb10361ecc4ce82531b0a19846d14783864a004c0208a72842f085c8188c0b200d085e3c185c50bba085c65486611da5085e2e085c50b9e177419a9063042e48ec23b9082a0c70a642e78325246e11dc79e918920b132fe75e86611fbd1e0e2e787832062401c65f815b0f4e42dc31a8e0720c6011423b8a7d23ea00546b58c911dd51e0e2e7921324663f74197878308ee06248164783853244fc865881b0f06378291dc299227e432c40d8dd30f071ecc3c152138b9e484c7ee8f1d04a619fc91cc4a50f89484e14c85070b9e48dc23b92130f4e42dc31a8e031e7a0114093825322ad484e2e79213200548de14c913f10361ecc4ce82531e1e432c85b8da0a1970a6428380452195222631a91c7242208b437582290daf222436b523586621fea919c3310f7d48c62188ecaa16f007c85b51978c6a465a917d0e7155948b68dc8d38a4573b3c3c08d8890bb11dc1c4885ca4531fcc3fb90a1151f1d345474819895e20620dac8a503ea138411a81cb054a06d46534a9b871229848739187153517a600a85e880f312bc12a8079144d2c9e121866a9177005450c47a3917622a40d58b2703b61e8a3dec0db0f79489e258922707820f0c4ae522782b61f0c1de85f087730c942d883b910d9000e0018001049e0cf4591433b89620c9412b867b0676487450389070f8e1fcc5538a0b8ee224b607880d68cf712c412b91d706d603cc077892d154d0dae258836b08b90a5e505881284fb27a488c88130e721db425891cb04ae0a5c33e867b01aa15ac13e8710a44b3a845fc8c911a0d469678985d31fed31b67638c6d1922350a41cc1592349206640c84591026206c83787b310722a62911c38917bf068c1324a8784a62a1a41cc22d04462f7a40cc4af10722062130c4e70d2907e613081f9033548860a3814b01a1475679683e31a191e8e29b83208da31dd43a691d4843f180410f86308d9712cc22e86d10d961e8c4ce521f895e1162546c2431519487687390d1120e0cec88c521b866e0d6c1e3509f8fd6206c84f5219809214142f8521781c61bcc3d98c8f1bb23d9c90284e10bae0a4c553900ca42b181c7c552138c6a1e9a5b5c32500262daa908c6350d4e198a907cec918e248366488d448db3181c36c520b88ee400a904d0dd1bad062631a8188a40b07d483c9204a40f2434764426b84ae09aa902c4e10f520b941555203a0063fcc2079004a3cb14140248325049e47945914a5f8e9a297a3c0c5d30f0148062838fe2a3ff39a43028fe0a3fb39a40228dd6a3f714c41ea47538ea611c28fcd06f215e297a8fac01323e9425684a90dea3ef182c74b51f5808229f61928a7c905f22b441751f38c163e528f8c29d03992e1e2828b86905f141440d880b105e2e1a421c84303992c761928b1c8e9308b40ce87488d9f1b3c40c5095896642528f7c2f70d0d42563b990d1212947b614c8a72a3d712cc23b88391311475e259825702b61d9c2f887712142035c0788aa6921b095c259867e9147475c486427d84fa228a8f4c4b308b2475e12991d6a3cf0f7468751e5867a21b28f1c049008a376a8f0c041008a336207dc12701f546c623b815b2361438e812860b20b9265e282899712f13b962728542995f3b946578c911ac929ce0ad8a7299f71e1485090e299df33bc3058cfa9ce739cc0238d7e943308bc50c8c288cc311dc33051df88ee093a338c3090b420c4415586709e471414791480390060592185c30b02c92e060e881e71701297e0d18a5ea3bb15ec2cf47e98c121fa28edc25520911fa63f5880b0fd11e0e3c187a8a12b42544be51d9808a049c8e98766a2cb141c14c90dd808a049c86e87669e733ce43474ab9845a2ae23e9c93f09661f4a68acc1119223452094c4b312fa24fc12e91650cfa04a4093812b03021c440ff889f0f2207b2451c0db230a228a8ebc813103641bc3d9818115222a6258ec013163947564be893f010a002a8e9c77101ad474614c8b44a39f2e0c6488ccea39b11dc3f051cb896620e45534af791522bda8e4c635238f1a9c334465da342106432e912ea38b078433351c38c0e40c25a6c01316994706353868e8dbf056436f51bf87b625e257bc8bb15ee06ac593819902ea0844176916906411fa61ed80490fd12f7e5ef8180a37b45a401851b597fa324468450c582b643148da51bb85d61a1a8dccc9103c22f928dbc8a503ea14d28dac2530bf22a440c04acb8cd6198c1458aca95cf056457347e98fd20d02609c22d03ce304c0ba51b384a6222a848d0910b9217147fa51b1864a18128d6c1d1175546ae149899ca34f0c940ac8b2e969b0c945a651a5a1be18ca428c25310a146760f088431661464608480f494e7094c53942178b66085c2e6518b848e29ca8a8c01522a146061ed860922c545fe3e3877c8dff1bfc37051799be617046fe51778c123c728bacff10b823ff28b1d18710121fa45bb5159819a33828abc78913390ee6000918721a20ee41a2515182ae1f2a8a5c52b07a926a60f789a8906b20d457c4a1b845e286a8a1c22d0212115406180d901a51d4e86b852b0ea542b61298f0c95eb42b457a513d8082335a4d4c1f3135144ce3d681808f970c9443646158c2a147c28a87ca842f) (ReplayFast.packedGroup 6 0x2c5c01c492d81ce18d42e085cf0f4e0c94001836b02b6364c86f89e10f8e11b48e3822d048608a47518293063a11d21b5c4b104a624b41b580f301de3272496c2530962056c3b385f1141629ca451c0f301de22263ba87b30ff708a406987e9845a03640624783985e0d02341ca091339039e00180e70d060c940ad8d9309621e0c23b8b6f13c2204c408881b008a1db483790890f66286c1a183830fd242042db87fb150e46d23fdc0171d4633fc1298a3117891fa66cd8d890b8a2a1a3c1c15b1b2640b2341c32502b6364c25880410ece27842f8877108ee3c7c129892d0f05039e2e780030662420407386830fd211dc5e689e1164a0f641ea84fb06d6094c6c285c5239d1fa600185cf0d060cc4258815b064a1fec8ec8b2504a61fa48898eaa8ff736440be8ce08d07085c0ae83310962056c34187e9224228ac8ac47e982b60c943f4829723b2094c7a147e988a6193470582530cfd039e258815b16d6289a001c0e713b2000c00a80e708623b122c4d0dd0b12450c114429782b64592001c0e713b2000a0d6c021236d03c62e981b7135d000e07380e302b60c9400184b304ae476433f81ad01e248647f18dcb036b00742e981b481e3174c198899101e106b62598257064a056c8ec85d3052e48647ef8dcb23d608d40d68ebc852f0c940ad84b304ae476419891d70fd211dc8e5829708b11fa63fd8dd481e348146ec400381ce174c001815b064a03c480485c10fd2038c0ad8331223e4034902850705324822078c00301c6056c192847723fe11dc07385d300062bd45928ec91112375a073c00301ce03c40098015161a170441784b304ae19fc787918b02520a4c0e7863704ae12cc0f3893f1d8a228c3d54129954e1f043e3876d20de1ce48688128905f35148e28ec881e3039c001882f01e127463b6881308b920be2e8832f0b820c9488f882f0966095c33f89d11e8120be2e0832f0ba2447c0ad832513f23d14283829921ba369400f90b7105e3c824fcc5c1065e174488f815b064a27e455d8299206e22b44058d9d20c12aee197832514e60124022908d1bc927e612985c1065e174488f8325216e48e40ad867f23b23832078c32501e23c3c4e8c25702b642543d687c70d9d1fa67f088ad101636747ff40f180064012073cb0d01cd03b623b877d0f66427a073c7e908ee000c13480ed002a004c22984cd01c60cd44e884b304ae472c22c8ad10526204c3b680d701e2039c56b89e30a96128c2778abb039a0ce418c8ac293a33b246a2817d8b8a46e2076c7e908ee000c071832502fa274425991cb08b2204c3b68f0f01da25f24e8c15b23fd05f60be80030fd2274422984cd08ee09a4071832513f212cc12b91cb0fb60a4c1ec83d50a3e2b8c51280ed81da475a4fcc00302b631c476485c523ea48324e8c477117647ac57a8fe08fd32c3400182690bba114c19284cd201212cc12b89010fd2424476389d10026368a4e8d1d7008231b23f4c2570966056c192801523b242046ea417d961a000c2ee865f08ee05f410b87e90b8a27444fc91a51e2a0a648e549f9a3d240124e8c0030cbe05f410b87e90b8a114c32087a682fb000c32f90ad02f91fa69038eca8cbf4024486900a842f11dc57a417d99523f8a001c17d00061a9c2e085cf036e2bb40748601089a2b820bec003042e05f400a89d90cbd05f600182170b9e056c192817d0042181445684770fd2416232fc65f0fba10c4763465f88623b0a0bec21702b60c944e8815b064a27e47fe40038006085c32f801502fa2d9c2e08c1296cf2d9c12986a11d412d9e2e0863b16ce0f6c30491bf132e201c23690a11382471a5b3c5c1151a3b0a0bec00302fa2d9c609417d8cbe005410b906302fa3c443ee8f0ca0c717742e290910fba3b0a0bec253002a004c10b90830fba30a4409881b20de1ecc833899d045a0a4c0e781e702fa06740ba8ec28cbf000c10b83250cbe1a9c2e0863b0b9e056c90c8605094a11b48a28695238e1c6c13f82628cbf085c32f82171177056c19289f9111701241928f110ad3094c53982930ad2056c1928049111522260d68234905f056c305882e80072c3400146a1848607042a3465f8b9e0c9491c92188007085c350865f111248c4282860b0005222632f85050092173c2ee8325236242448c4863520c611b48e3888904863b2a444c60b1111197e28288bb227e17048c5860b0cbe11b4444518b8b822a34765513f8bba42b4848913ea15b1f74614881b0f6642b44ce8299200144fe00990839d8e368e6a181c105fd22ee024815b064a420c4fc8da29113170414c88888d43173c10b80490a0a005489f88bb23121a9c31a85c102b60c948c5846d238e08b490c90df094a1f1c350518b8b82197c3089217103546260ad832520160a640db80192316066289fc01500920c9445d8da32107170431a85050092418c23691c7045a214478a82990c162222428c15b10a1418e0ad86049b47402c8f68f10842f2c3410b4c13865e441a4c5c25302b648b43c18b1d05261eb43e381cf1826419a0fcc23503ea07e46564217842e262c7ee462b8c563c1a4c5cc0b1315191e40d87eb0c8d32fe11680c693170cc42e789911316171490590031d8a2bd600a8af493170cc488346d58382457232fc6a70c6a0a6428385cf227e197c40a881b045a22143d99197133a)))) (q (q (ReplayFast.packedGroup 6 0x364a047d0cd0962049c04780d3145a100c2a1812f0bce1cb439a4201980a006409484b102b60944142838918c22d945038b590fda1fcc3fb833b09f642243b890a116d620841248253146e000463087f30ee21fc488287ed0e8611bc1c48453180a440c200808f002e0aba047c4b1024e28d404780d30402150c098843d0bcd0abe8e785c90c990a16001812902fa300c128833106b2003c1428001002634346488b31238a005c1498f311b3e11dc09390cb21763cd427d8656850b04a40be80030662003c258815b002e28ac6cf4251825212c46028285071231845b28a070fda1fc43f987f708da11bc27d9089220a1dc4850910307aa433420083d921e227c400088210492094c1288bdb002e36140938a35011e28b44448201052b1dfc14a8300850b0cc409484b10006056c192817d1d4a00545138c8f2102367a09dc1770e9205ca094cb0d025204ec135c7bf0b7616dc0068af6832b1ea411a84e103f20b944224129827604a40ca8015002609ac0f08b3103960a4c0f391711e0e3c343ee86f484d704a40ca801302b634e42d28d3e827704a40ca801502b63af42d28ec282530cc40ca80150026000c0718453001e48cc00b8683050a1334134826b08620abc1298843027616cc2dc920f096604a4619829319850abe78991cd0de904ee0ca8015002604ec8e68ec903c2351209dc13b0fb21b1209dc453099a038c7648ec70966447c09d8c3284d70a140ca8013002a48cc198800f002e1a0c15785070532432c1358477105e197a142c1950026005491983e10b660a121f0c331032a003c00a80130002000c19a801707c2448434181270e96190c23b85cd0b12341c5988293217613ec488474b8dea1626129858910851b160f08d428d0733546c390d91b3110c678584310d890f861988195001e004c00a8017064a1a0c1f0847721960aba1f0c6f504a60f8436f82af0b6a18d43038cae8deb489475085c91e210abe78a82af0d8b094c42146839b321bdc37a4195961a065233fc1e70e290696197908c832b0c940d28195009219fa0d2c325034a161c40581950ad336747fd4195832a3f720d2c1a5032a0c942b486c5052613840ad85a51ba115a60fc8dca834b06540d285690d060c9436282930092056c0e781e70b4a3c3438ac15b23651a0e75e8f070b92262a2b4c1950ad21a0c19286c5052601240ad81cd03a216945368f0c8d8b1414024815b24321cfc67d87668d073c1c330c253036115a60ca8003064a3f6478580490ad106960ca815b064a069480184770cc218146e54661864a065423b815b0c0a3af4783898b0c5716dc84041a5832a069445d862a834b06544458fde832b06946038195064a1984022867fa3ae4012330cdd3246a06920cac1a5180e06940fc8661034a065433f8331164a11dc80181890b923b1233fc1f90662056c2298d8714fa27342e48188832b06940fc81950cc301146e94195834a07e42eb815b064a29f439f87370e461d9c2368785215e1db4850819503ce374c09386970802440c27d90dd01ee0a4c08481cd03a211d4116822320e106560e781cb052607444ce819515f107e62eb801d03ea229412f81f88ca3068c40145899d8a07846a044319d82078469e43e19086038c15782990cfe42f425281e7039e41e470482aa855f3b2c0f08d46850b3b146348c911a81069658681a484fb056c022876721421dc423681270b1106c651981a30f56200c8509050834b3c3c1928839008a04ce3ac8dd281cf113454940038006039c2e981b700322bb407881b105da099c1428283006a1b14227800f0c623152001c1a50266005400980e70ba6000c21881b701e2091c258867f15da08d4775827d024e035c3b6881319323b4a13ec01916fe333434089a8826704cc192800302b6364c33d80e7096206942e981b701e208d412391d91bc908e60228de0840b056c4c14133834a0c94001815b1b26039c2e984b10bba10c40db801915da03c411a824723b219fc9158b951bce26a409985c10d4e03a4300844d15263b72099c32502b6364c5cb8b9302fa12c422987151bc644644f0822f0266206a0d3c01d1439069619887bf01cf1774001817d01ce06940d385c5002634540e0921d04ae05d43e389c0834f0054756890d067609f41c38b64834b039c192800302b6364c2ee817d0cf63c8419884b1144e0c9464790811b4905f619281a506d5039e2ee800301ce069400a817d034e17045468ea31932205439e8d9d1d4d069e2ee81a5002a004c0d385c503820bfc6848d130fba343a0d3ceab1d461f74753417d8662420400180e7002600542ee81a50662103c0be8b6f10221d2c40a878510261db423b85cf0cde12c40d385c51b0a049c06b80d3049203641028651055e13941f04205800208b41119191017d069e89081a7239e46e48658d16834f1984757417d9a2605f475541a5802a12c4129921d0f5a1f1c8358181133a419c0ff829504e6069c3db87b10efe44dc11c8b6f16b2204c1c387bc82671dd43a087b302c6059c3418229040a092412882950349039e192800306d6039c31a85c102b6364c2e780e30f4e24b402280411b3604cc68447db83a20a4c0e441338c6a17042e787a717fa005c05691b91d4604cc2369211238e0b2c11f89871b1504ce0568017096244643ed85e910220f641c190af0266) (ReplayFast.packedGroup 6 0xc9c1948c5a9253262c3d0418b86220c6c0c5487592520cc443a91030b3216ac00790810036109243ac1d107b2001c4bc8015064a05540a985f30e6e0e0c8578b1900791bce379887494fb1bcc5fb482f8de620ba1a5c6f3069525a6379896894eb1bcc63743b98de60ee2536c6f314f928fe3798b6a946f1bcc84a4a358de62c721ddc6f307751f2e37987ca8df31bcc37c4a318de647922d2c6f30b4928be3798b4c94571bcc8ef4a1f8de647624dec6f3137928763798cc094371bcc6474a0b8de62bba23ac6f308e928263798c7a93f31bcc54449f78de628fa366c6f30d9927c63798b2e8a871bcc2a147b98de61ee24efc6f313bd1816379860488df1bcc23748b98de622e23b2c6f30ec901d63798074876f1bcc1db486d8de621b22c7c6f30b1d093e379824e93c31bcc63549d78de62ce22fac6f30be927463798b22939b1bcc53a47618de61d822c5c6f30b151c8e37987228e6f1bcc39b473f8de61cfa3b3c6f30ecd1dee379877a938f1bcc85947578de61d5a4d7c6f320e916c637985b093531bcc876498b8de6437a005c6f300151a5e37986968f871bcc3e1466d8de619b24c1c6f3215125e619a85ab0b421e5c5f5492d8de64372494c335122316ac2d083f4921b09544124245848a268a47fc243134517ce37985f291771bcc87f48ad8b4e05442d081531346030412184a2914b13ec14980669147126424f85ac81571bcc30580aa81c30384062483b89e220ea445d15f194e05da424c7791091066e00c819a8f0f108464f848d0ad909be27684f308cd08de220862d06ce0eb42e38704821b1714086422384de088c11b47318e6239749008fd68e631cc47f785091cbd1cc628285031cd5143639887870a19222600c82628abb157435b40f78a0a03da0e4c1e1039122060ed81b902e521d65fb9132891b12342d4485797ca16b433b89d6908b09fc4e3482f8656437a411c73920de41ec257825510ea2a1239ac5c1092a16a431c8467239215c439a84ce904302fc06285570245200e2578a1e8ff717442df40fb808a03ea3f8c7f10a0a141c7da47f19f8214247d547e98fd2389470c85031c2d1fa676a85090a0e3b323e8ccad15d91f162eb85d909991ef63de8f2b1c5a142478b47bd8f7a141c2818e2a8f7b3c8c71c474b917e1d2a3dbc44315c11ea63d482d28f6312cc4e880d68f5314c42a683d28f47166c267477f813a2ea40504193803a064a3a9c55d02451c4e31c84670b8e1a0a2d4c63908d113d627a85a882af00540ab83250e251d2e27389c48e93152c27385710b591a0e341914c8e6b20ec334472d80860f741e546f58a06182c36946d196ea45bc88146cb8fa2442c4bc46c5a0da0fac31691028d070d5c83684688cf745341a984e72145197e8a380fe8caf0fb41a9464d894a1a62094c2110251023e3268253233a302c047801304a6043c90e8d408c9b023c129864d0cab4874087464d811e301400a80ed80363b12047c08f110203b2323c4770c8d03b62f88c0b01d9151e12185468be3023c1298c0b108607443288ec4811f295c047415996ea156c1ff408f82b2023c076c253064a20e442181e10be208041988e650dbe27b480380ed001d17c66a0803f1ba50566129810f011e0c9485c8477182e094c36f884303c220e4198825302b217c432686d1007e206c6b08d670d9617443ec8d6a8c9b37d47018dfb0ba21f643038e068be317c401f864d0ba23582326cd6721e635a22f8ce031c0a103c6fa408f82f2295c04745e98bae26a22f3c0190f45162602388fe8abf004c58f4543864e437a237c329115910c619585f087fb0c9c8c943e1866244821c7c01915ed0cee18a83fc860300542af42af8b82465a142c5c1242109f61998b3484bf175c12f426b802e2f12128c5d10f8900e60568017007109263048ac482b70aa40c64129820e0bcc0fd40ed8a562bc41548097020d023e602808f00363c3a047cc0500363b14602801b180a023c25980ed0662480a047c3250006094c0768017011e11b4094815b1cc2373c01f8d3d022e2d3c060822d004643d44114205851209120adc12904a6005c0ad803f1a8239945a7822d0ca9056e12983311aea37540ad840f1036375c36f845d0d9613ec6ec91030c6e1d4a0bec4fb020d056e12987750f6604be06a87e920cd04a6129815b10a21fa442b408fa13e17a451787750f6610cc06a906704ea0e3a001c00304d6023a079c40713ed03be00e800f0b760652001c08f040204a425880ef0026000c1c48c6116b2281c90e87f30a0a1f1c3b8882104a634248e28f1e80070804094800302fa3c6464c88150e7a367479640ef811e0804094800302b60c946c9836b1e320e245ac86cd1e3e01042e491b4811f080409484b102b604bc1c48c6116ca2d6450387ed0fe21fcc3fb847308de0cec28085050e8644143b890a116d620841238249040a03bc0008015011e09446c440ef8962281c5b2846d02b61b3407780f30ff5094600e89290f51081609484b1025e0e245038c610fe61dc4850882104a6056c3fb850516ca11b41008ea3002a228c366412f840204a4001812f002a3b3c64c88150e7a367476f412f825e080409484b10006056c1928d931d9e09446ee804523b2278413e8223040909460ad8d930cf607e4810412f825205f4100800302b60c9478c8ea5002a)) (q (ReplayFast.packedGroup 6 0x16c6518b5e80b7016c44a8201016e016c8a58bbd114a2e2c093814f115a0cac4608525189122b610080b700b6452c5de88a51716049c18b814f06123064456801117c222a45fa826304a602f451048ad840222945c580b700b6452c5de83d308021aea452c20100b602dc8d083d307aa3144620840109f62574624405b816e259410080b700b6082c5c5859902aa053c2d58bbd024e22944b988ad00ce071c50a8a41161a107a456c20118322ef405b820b17162bdc0aa8127029e22944b98ca316be05444e580530b0e202c622804309f60f1c2038b0d188122961008c4519462d7c1ef8c4e8ce71d9c3b588a480b708046518b5f00b6080405b820b17562e2c0938bbc840302dc18b814f0612080400a80130ce6328c5b18b5716ba22a45ad826304a6082c5b68b5107b62884093896516a919ce05b8c510402004c00a8ca3115a2d5a100c0b70ce6452c1ea83d3041613ec0038525080227c45cd8b7d04022e124f8c325062e0c4418d83090d762a7c58689c3177d25b625887c28d7724b407286968ce719cc35d8aef016e25960a7815112c91aee05b814f02a21aec4b2ca1315111aee3398bc107ba1aec003804315762f0202dc05b12d9229609380f5114a2592339c673008227c41ee86ba93e319cc0208a6d0d770c9403d89f080bf1aec01e405b82aa053c0a8805b1396015c4b9405b82aa053c0a8805f00b6258a339c67316e12bbe3398b5494db0f8c63c4a0f802622ea4e1c4b1169926ee2cc85a123f526062598b4c92db05540a78151141e270c02c896c92cb049c84d873e925710043e140b7829e054405b91af18a60c9405b892b1576001c4b28633184626045fe8a73002619cc5b14981979a1efa4b2c0b718a62aec00384fb12ca26045448ca316ba004c0a88153211629b24c0c32519462c6447f8981002600545ab498182a2054c005898b10361f1c30891730451259605b8a8918a62aec0718ca3184e001c192918d0026262c3e38229045a268a495c0b7029e05444958007020124ae05b83af15de314c4958673161a2aec8408b6109f62cd45a8492b816e314c192801307ba05440a9892b13161f1c8cd8228925726ec61e860b12aa0f2a33fc4fb020102f60aa815100ba01544b240b78b3205540a783110b420c24155806709f614cc1e981cf0802079c05b8c19177a316414c8b4517162f748b88bf4816f0c2418882ab0b3216840338533039e079c1e98401000e05540a78153064a02dc5dc80bd00261a5c5c28bdd23422fc460e83fd16422e4a05ecca316b902de1848311055616642d080670a66073c0f381cd07a6100400384fb0ce219fc31c89811256079c2cc85ab06360c240258013162e02f43d380b7084902f6188831b01792c5e1928b1693030c941e9840102aa053c5eb8ca316f6004c34b8bb28cff0c2418882ab0b321684033853307a619c433f898119462dea4c0c1cf03ce0f4c200806709f624ae4958ca316aa47445a8492b866624aa33fc32506120c441558067039e079c200800702aa053c009867f179e331434b8299175a29cc5ee8c0c8cff004c192830906220aac2cc8067039e079c00386710b562f9458b898b0f421f1c33f8bb7003222a42128bb50bb2260258bc715162d2f96009832503ce10041998155029e1a5c5f2829917672ecc5ee871518292f965398b170f7e2e0a58bc155029e2f7460446738ce6328a571c7410ef51fbe1ec87ee95a7004423a495589f62aea339c87517c918ce2938aba873b0e0c1aa43698b4e1684893420b82aa054c00b90e50416304c1b4803684170e7400b8155029e2f7418b81510b56168418d820b04fa2c348d18beb038a314487b85cb07fd082e618820b02aa053c5ee81530fae46843198017013a079c1298673162d18ce5fa8bff00062a245db420b986205540a78bdd041630240aa801702a6053c01b838317d602740f390e508022b8c3198253038e43444aa806715a631c2105c39d002e05540a78bdd0b4e0c5c2d5831b02a6468c60181c52242172c105439d873a304e601908098230aa4295806695c72b8c421439d82aa005c0a9839d006d301e1ed89cc98070cc40068bea958b2b146084bf7896e2f4a51bc32b146d2b4e27d852515a6317a5e6c33106662a245e64afd93162bf25f5c59902aa053c2d5841d013d2f8e2588a2697b718248714bcd8b32168419883330a5d05360d1814c978b01144174ba996c200445f14b3788022cda5cbd06b21a605a25c9c32702fe41bc391483f8fe620fc15d4b4d86562d32520c07f010629025bfd0bf138d2cae2368b2a96d741ec4d44b67802a058a5a6cb1d08b92b865708bfc93ab0c9c4ea48479316211a59cc15102a6124c0604b35880e19b44f0860b196d24a64948162965f44843384b25a1161842591c32d223d2c7e1cb8702963b002c40d4b198b4e16842518c948ce3166433849d58016275258bc599029e05442d0806701fe14ba57bc3250652311257ac3df13052bbe2cc814f02a21684199852d0201291e25884b7192d26ee39e873e819316642d5841f029e2b444dd8ac70192291a571c25304ba30e2570c40717052b5e15d883f138d2b46634840718f92b161298c389577053c0a8810094470d8400587f692df053c4b78a22951b101c1b04a898b32053c0a885a1020203fc154852c950f0cac1948c7692f3) (q (ReplayFast.packedGroup 6 0x24fa02dc4af0ac5015e1928055868a014e8448756809b02d43848c66805b01541be4007809a014c026814f02a246bc026863300f6001c016832700ae016c5ff8a73184d016e03d84b100fd015e02d8057009a18cc03d8007005a0c9c4c587c707b201f406480cf184e2a9c64b40cf809a18cc523807f805a001c02cc32700b101f60268c110c6600b400383271316214c3e3814f02a201f433f807e80fb309c6458c9b1926181c376871f045218945f3822d03a201f40bb40c9865a171c0c4407b80f62554026405d880e45ea02bc04d00ae255403d405782aa053c02b8bdd019e001c0168327019213ec02e807f10722ffa064cabb009901fe2588007005a10c402e4057809a053c0a880570cfe01ea02bc3590b3216ac23d805680bb001c61384b100b901f62e5805a80f7001c016827100fa002c138881b00b605440a98b39164a317a033c5d121f101760168b4d184d001e02680071575015e029804d8b320c442d0830900ae0134299805c809b016c59c80c900b605440aa84d700ce2de41388c7117a6015c66385a70b32133c01685a10a62325c4dd91030a0e0132033c06700f609c403ec07f00b501ee5e5827100b605440aa84d700ce2d84020802d131609c402b806718ea02dc6324067805a12dc03387c30802016c02b859922062ce43d4406780ae0c44184800700bb0aac0334057819209c4016805b02aa054402e84d7041e015c5df8bf700f624ac587407b80ba032402b8271177e2fdc193805b02a2055426b820f005a2f0c02cc00b144d015e105805b02a2055402e84d7041e03242d3859904e2133c03e805700b201ec03fc32b1672317a03dc0c90b4e166413884cf00ba016c0a8815509ae083c03e805700b200b450d881b1672317c259807b08b1016609386bd005a0c9c25b86730e461f0c4ea8a1f0eda100412d8257220613ec49682b1029e054c4d684e3145a1ddc3e7829a80af01f4093805b02a2055402e84d7041e03242d3859904e2133c016814f18e22de419386731672291c50f897700b2015c5218a11031622a4562407d80b605440aa805d09ae083c0648271005a2e445d88327096e002c3e18401161e289c5cd405d84e200b44bc805d19460f64105807d00fe2e545d180490c1221b203fc07d04e225e4064802d1436202c03f8c8518e232cc203860922f501fe016827112f201f402287230eda262c3e386731436202c3fb807f18b6319430483cb01d62a9c60e407f82aa054c58382b9031e09741c18ae1003200da03ec27101922f4c5df8bc117922df425b86090ac5017602d8b39041e0174236827112f20324016807d18e2317c5df8c5b0966277a03ec0c9148e09c44bc802d0e461d9c83d90bf00fa11643e6820b173501f622c8c7680bb03242d3859904e2133c03f835d062e0c24105826700fa017418d435d8c7e118a18dc0c9005a2e145d88b7d17360cac8eb407f80fe016a138c15300b605543eb42458ba221ea107c20b00f908065b589ea81930c5c02d80c90b960c442e382448193016c59c82010ce218ec02d815102aa135c18b83090192098c2d38599062216ac18d87a70416257c2ea842503f6132488181cf0396079436e869311fe1ad2100c31706120324131802d00b60cb42d38599019e2a1c338820b22421754264805d17062df45c88b9b06d62e12067cb3900b5032602d832d0bae2ce4597405d95a216642d5842302a625bc06480cf00b902f619687be80ff16642d08b390a5d017606589b2805b00b402d8151062e0c440a989a3225a030202ac5d50995014e02d8b39151100b60a8815521ee00b402d83170622014c53c84a10489014e02d815502a60e9c0e0803c805b00b402a8b7100a60c5c18488a904c5014e0a98151018223fc02d8b390b4e16640aa87d7099201fc05e805300ba032c1b489b080a705540a889e300a6261203fc155029e05440a980cf134a014c4b04055805a015403f805b1672054c02d81550fae169c2cc84c910ae01760a9805b02aa1f5c01e88a900ba268a03fc05b02aa054c59c87d706120c5c188831b1542169c2cc84c916c212c403f405580b600b42e5832d062e0c4418d83090402015464a834716722a8425884b316c22de42ea8b2f22920f4c544405580b601541a38c9480bb05ac02d85cb00ba12c45ff8895184d017602d85cb17f2225460e405582aa053c0a8805d12c601544e5405d82aa053c02e805312e50806107820110ad083e016807f0403016c196831706220c6c1848b3906ba0dbc007407f862e053c18488a916ba098c5ad8253144900b602d85a70b320c5c0aa814f06220c6c1848153115a00445b48b390fae080455084c917520e0c25889070fda1fcc3a18771005a25dc06b89ad04e201fc0ce81a3006a00645ad407f8bd617b421e820f09ca04c2016c15300b6055445680110fae2ea4184831706220c6c59c8aa116d208041c189070fee1d3425885a70b321324016872100b500b60aa802d0032005c5ad8b5103462ca403f897a915b016c0aa815102a62ce43eb8be7175208041c189070fe642fc060887588da446242bc155029e05444bb8053139d08060aa8153007a460c01b405b8402016c62988750b4e16642d585a110ae0ffa452c3890be50136258815502a20f3c5a689fb009a266244ac25302750806488805a816f181c2d8405b8402) (ReplayFast.packedGroup 6 0x3da1e2c6090789120e010848281c308ec070456f8b9615ba5b5c527130d26ce31a89b2873f170c1cf4b69875e2f6a5b1c01506852d862e091c8939f15344e747d189de1f42162c54f058911462e984508b07160c8f749db802a276a1dbc329076d0eee19383ba8f730ca43dc4605865218125afc6a70c6a170433182cb23912d7634a857b0d2126c619589b096b713242cc4b579c82094c7174b558d321a4445084c90afa2d46275814e969701247194b45842a421a59dcb7f08b912f62bc814f097a107259ccdf51b1e3684701889d1c092cd625e814e8a93095491142a18e020a8226ccf6509623dfa088c4d90a920442597c523029d2c9e2bd91ba964b147c8814b21a1c21a1a58ec54d0ae2053a58ccd6f1b2a000c6cb47fd8ae61454208814e82170a143fe810a903f08bc0eb871f0022207a452c51d029d151600988a486430e9c53c86d50382151218bc25b07ce0fac190831722052c5e2b884cf0b3614ca278c4170822053c27889a2952711245494b138c7a11aa587c3250712282c91785b0837306e40b840cf87b6033a57bc243018d2bbe278880495c3005c056877e95a30c340f181ee832f00842ec819693cb172c86249a1822e01b2158c417082217a44bc82b106ad02860e686e50ab220b204fc09f13ca02823d7c333055211c40078107012a1eba422c75b2112018c1a2810913411ebe1798cbc8337066c0e242a185421b8a170c72705c204b239dc4330a7e21121f2c53f09b61cec3d783e4959b062c28f8644899316542d184c8958b010c4e8485f90be0f1a20ac415003e0e4c1bd49ad87ce053a32bcb3d0cae18a422089ac95770cac3ab4201865608022d4c4910b512a8619385b0953f11b406c82c8816b104405a407d8b6a01f254bc6950d220bac8ee4a898b86001a543c117017d29c625f8a6d8916053a52ec525086d291e24a85c9148718e45934a418b8e001a51ec5b30b7219a2227c441089e027a4b1c38912c621ba516c41307a528962e186149443160404d8142942b18fc0034a138b8e2972508c46d08c916263048588829345340a3c5b508cd03de0a4814701ed19ce3058672934b006c52989a506f9280e30584070ce5155e2ab84a290e311dc37c485b895e21c41b2885b0c922b324fdc4fb0b11225e1fb889693e30b9417780fe93df1f3c17980fe8e270e2438948ad87b622b24f1c33d049d1bee20380470df60d5a2ffd0e7101217fa3d8c2570f61277e1c08bc70ae6152c89d814e8aff0afc2bf49cf8ae610fc0a749cb83b6438407549c584260c54183836a93770cac39146158af21852240c5c304a229e4206848109ce154c2bc839f029d04be3b890a1025d1fee19787fa84c313c413049b38b9e47024d8cb1d08b126b623183470a3e0f52359c607138e064436c449b8c6e1acc24d8a02873b11b41ce49a58af225e23c7c18f0f1e2a9a4d1c63d08d2119c28784bb029d261e24990fd0b6a0f544c3914c933316044434987868e159c23249858c1614244e848498d3a2a5c42485ec92f72eac5c0847092f30d4c8a6843f0bd125de01d8035089e0eb24b9c3e312df075c25a4965820232d4082465183a219424b1c4a5155e0d0a0f7c1cd03960a8c14e81ee92c318241ed8a0a92ab27bc825492b83462d9a488d0e7230e1e0e3c1836091ff14ac85348c3a08e08bc76c48c19d7e08bc7f546fd8b6a149c37e846a915b101c4eb41ef83de03aa289c51314b501f603e846a85930b2406046fd8b6a149c2d68468883f15cc37e835106ae11042da841f08ce143c0aa47e786520f7c03a47d780822f443b342f785ee1f5a297c0190a5d108e2b9842288431f9c21048a989160d5c2da8a5a91470d3c2da8468912b0ccc19688c3018d10ee19983310aea14b2098c43b0261222e160887b854a03aa42bc6391675211626d8337227120161d1870284ef09dc35247ed808e27823f3c2cf21251f5e2c1813e8fa3154c13ac447029d04c6271827502611f3e15f82e701d51ea628189d08eef2bc429582a903091d8e1e9815307a91d2e1938b6b150913de24284f704de16d48a645a1892216823a4cb13138d1cce79e822f1de9088e15682228e272dac1b04709865226a483d83bb076a0d8237dc3d90ec11b462f4914c8d8b0ca44364683802a29da003c493000d120e2ec8483178e15cc0a7467f84a619ee8358677a1d6035a0d7c1af036603aa1cfc43f073e0d4a143c30d050e2082339c50313c119c61c4833e800f001c2334633a1a60d92003c0070d0518b600391bc8c2b001c33d45e9800e228a2d6c0070e9516ae00386d08b4f001c4e245a1800e1c4a11bc007046d166600387488aff001c422456f800e222a2b3c0070d89159600387d08a6b001c768452f800e17a2272c0070c29132e003880488f7001c33b4463800e31fa218c007222d109e003898686df001c836436b800e32b21b4c00721490d760038ca68643001c2bf431b800e427218bc0070add0c4600385668613001c86342b1800e159214dc007216109c6003853484b7001c85a4031800e00c2107c00714e1082e0038a3c8317001c37d4155800e18b20a9c007187d05460038732829f001c2d640eb800e0c82067cbef08ee1d8a03ec0070b660e042b98bc708ce109c3f34067800e02d403e8066816b0f9c1e9407f800e007c1bd807d8e92440a03dc97d1696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c46945e18bc223342ef88d08bc317942f08918846f18fc5fa82368afb0e4c8a645678516220a11bc567097e130c11b863f0afa117c25c814f00fe195c370c393003625ac1a885b3087e256a325c93711ea192c4ab465d921223f432588f080ff159c11b86e100fe18fc25f84c30a4a15f65358b27147501fe2b386e1180601fc2be80b5098a08dc5998b8b06564124823869d207501fe05a90b70cba01fc2d9896a8afb159c3708c0316660cac05a8b35029e15e42be8af1118a37b40938e78966b0cac2b38c03016a08dc3708b331716131482484a509d2139c1aa832b208e40ec76c889d1e52008439044c5898a2cd25c5c5d1072e170c10f4b33816a13ac0a785710b4d1b862c8859b0dc218fc59946e18ace14545c586e106561b9c5f8832512ce0fac7dd4b8b8a2a15641ea4adf864e0cac7f44a8b86ae0dbc8a64a5d8742053a344c15516b60d42343c32b064e23047ad456785e20cac193836d89963fa2178c32706523f7211bca5d05e20c9c19483251f3608dc10686890ace08da178ca5d06460db44c88a5d06da0ca419282f1041a3eb2178c23715be130c2bd8687046e297456f836d09861c3419184a505e20bd4886911f0c860ca419285c717163ecc77e81a315150db6194832506da134c7d74b2186520cac8094a5d94ba2b7e56f85c718052b7e11b83230c6e16fc34485678af62c8211bc2370c6e29042b346ffa31e073a2b3c5670caf0ca41928fae8acf297411b44c78b8e195a11bc329064a0cac1938adf1f3a3f5c2e3865706520c9c1958adf1fae0c947ce8c0d0ace303431b8adf06520c9c1958fd7064a3e741068d3b17fe0c8c5f784c7081e0f4c31b8155046e1bfa606cadf064e0cac19284d31f392ffe192832706563e742e38fe7000a16bc27484eb09ce0d3c3318a3d06aa0f64375822d12de3afa56fcbff064a0cac56f8fba97ff2ffc2bc857106520cac881901298070c941958fba97ff0c941958c0317fe26b47dd4c098ba226424d6c3eb1359300e3fe8bff864a2f24106836d09a51ff61e987fd07a92ff61e983d508222d825fcc3251fa12fde31f8bf58a22296a5f8c4c3164d2fbe2b8857907a12fae192832705323d1a5f3c8a9029d0ace159834e97cb0c9c194832509263e6a5f0ccb5039d143629c850c97bb17d443b874a8d8b18243624bb790162eda5edc43516a92f5e31e80068907175c0a284c30906119a5e9c39909a52f46236812e96ff440c5b0c51916fd2ae658e9102951709745598a8b0cf91f4e23b87d289c72d8455c828483070f6c312414b89c6052c0c146658c6e1c043324bcf920e21dc88c4bcd895e1f325e5c6091a9d2da65b491c321c52f2619583291f5507c67378f6d00064042018c1f103ee00c43e781cc97870114667492d8092011c665486f803601f2057c0eb084e02ba0dcc1db03711dfe2da8a1f05b624b2057c017015e1dfa241c021090520fe12e84b7107e21ba5e0c60b0ef52abe2da90e7230e2abc0b44b978c1645424cac25307122e5c43781e70fe626540e74bbf8652011c4c54aaf894a2abc5b148b7808e101c51147e58b6622da341c6090d060f6c3f24bbb8666103a5d3c01f15492e962578a2693f712944fd4aad824e12c406b4a6f8a56041a03ec4c300f9286e2db8c5714de0c9400a80a7185618ac8bc80470f7e318c41c8bba906b00541dd478388aa0f1a34bc0470b6a163c55888ba814f29bc5d280a7161a45d2053caad174e2efc50d87eb0fee315c5378015064a2f043c18383014e0d6c50f82531775029e19280150e6e42bc05388350d2d029e391875f0ece1dc40ce81270d2e02340bd80a701a2036401e4bc18b6e1efc6314b3787b211b41e98b3708cd2efe2db8bbf174e01148409178977f29bc5d2c5b70dfa2e945dd87bf011e318a50dca1b155b1d648bc4a1b936e318c5378a1b174e1bf45dd808f1749286e62b8a6f002a0c9450d433fa1ce461c556833e977b18241ed85b1230e0cfa5dcc5b5002a1cfc005873d176f1fac1244bb587e20d42276c4ed16392ece2258b1c94f70cbc8b3402d8b46165401684c880d301a453d4afd859e463a33dc2890061022e7009001080e40aa044c1af15d9021e0e79103052613ec07d4085864e021433d80d719061dc40448766810b0c9c04287f706ca022c0438afc810b1d3429e808520d52ec612a810e975b22fc277878f8836053a367c2550d9d17ee2fd84e108020a4c3c74ba9872a12e41bf4ba3851a45aa284cb9b1f0214247b44b9b8a0a141c7ba4239809208e25cac3f306a12b4e0208ad28d4745043514b93905e0cac2d8455d85a215721becc8d222a0df213dc25504f52e463048b8697172e2c75c49bba0de26ea5c5c5c91f612e163048fca970718246e14a5f8e82297a13dc27b10f12e0619486090ef52b4e0eb8ad2967702b44e946c78a062cea2fdd1030d8e31cc270421f843e17ea18ac315061a07943464b7f8a1e053a085c3db14ee0d04236838302152df62bc8c2c96f7073c34084268907152c89d848296f308fc3a24b71871219c4558816893df0c1c4f7454f8a9e1ada511c32714451ebe29487ae930b01244c248ad808e22b24b9c01312e5272e0ef89ca8f53182c3d4407f883201fa5b6c32924310a5e1958296936b182c4da42bd864e271a088c2bd022128961cf8a24934b0e644d240f78092) (ReplayFast.packedGroup 6 0x112404f831301063f5204fc0c906520c9c46488e111ba23642b582748107020c185843f088e10a4195832501220b1c0648fbb09863f4c387809f06520c9c46a8933123a09d620588590d71027e163832b064a0c2c21f844711ca3c0c7dd84c31fa6097404884a50d861b04881844b087e16542938e551692027c6e240838896112421f859506560c94185809106220b1c4a788e1126222ac36186c1122a25040e388ed01063eec6e28527013d0246048807f0af64402048c31111d202445498952841318e44c6409180fe0c44474831312b20c54163832506560c9c0488fa91f3a1bb47d2843700fe0c44474831312b20c541638325064e02447d486f10dda0cac7ce80c911ae0f3c1b7845f126a247c49d842f0bc6136c1c5820908f9024606488d701220f3c1b78935123e178c2178325064e0e343da88630d71024603f831111d20c4c4ac80c911ae0c94195832701222524034853b116210f48818367123e16b42f1893b071a136c13a4315864a0b1c7e5431186560c941638fbb06160b1c26183251fa607440e684c303960b9c188430b89fe0b1e1f383eb030e05541b791028433061c1b7821907d605548814219830e084c1a4832906560c9c7eb8bd7064e0ca41a3836f06563f5c03f84f50b52205c1634213830e07ce1a3834912d5061e06483290656061c273834d0aa6053c30a821303e60fb410c8a7111ca13148078f17202e097431785e115ca241447c85e311950866194832b064e3f5c50984c10aa9084e240818706520cac19381f307da2f947eb41f3830e154c1a686150b32440c1fd41878e06061c0f9914d0b662cb20f9c1f306520cac1938fd7229a16d42e384690aaa12ec58e41f3830e0fb41f581f32206149c27682c883e71c0c0c38ab909d60324195862f0bc240ea0c3c35501920cac1938579030e084c4d684eb03e63afc1b9837517160df42f08ed683e715e44d684eb04320fb41ec80c9062a07cc1958327000a16bc69d8fe503ae1784313821d061623642f288e2862b13ac064832b064e13e41b98fe88433032419583271fce0dcc1ba8b8b06fa178481c421389a60ca40c3832706563f5c1b9901100fe40641aa8ecd0af2032480a86ed0426053c1eb84eb09f2235448e89570bca403a109c3d906520cac00285af0ab60fcc6a481d7197e12d20c3c579030e118455141878af2053c25c84bb030e28948a685c70aa9061e2bc83cf09d1032610c83690192061c2bc821306d60c541f583cf02aa13a623484618b6a25e218ac3690192061c2bc821306d6086418a84e902aa2d84454436b89ce29b218ac35106d1084e0c38369088210fc1a88187087e0864064845f07a9061e03f821906d2032423084e909ce440c29a8b3d0b86149c1aa8323001e0c541b58213030e07121b5c36b039641e418381e48a6b08641b4846109ce2a2c881446186d2086423083e7157112fe2d985b9000d11861e9821887271864470429b816a2d841e840c986d2086406480b505360e4c881859912d50e4e1b480c904320ac414dc0c906d208642d9829b03e70dd4390418987260bf2064c36904320c5c193832b099a3f9c1b48219033a0c8c75f80c91eb607cc69d881f03123fac2078fe483e722841f68b3d0d120f520c4c32306560c9c028881f0f363fac83785c7031228cc78440c9864e0cac75f84cd1fce01fc7f78369033a001414981cd039e07440f381650f3641bc0bf8f090f8a061c06481f31fd6108431686ed0d0e23da04fc01f013d0dde4dc89bf07a50da6192832b1f7613fc25c821906462ff41bb83cf053616cc1b4429b80360a6a1bbc21906462cfc881436988c216fc1bb800e862312e45fe84bf06d2332429a807f05560c3c1868207062241e229ac0911766467a188c26700fe12e45fe90c1097e07ec2ec83110a6a10441b385a70b5a0c942468aa311062fe42da821f0c96197434e82571e990da625c8bfd097e149c04885a70ab625921aec35d06d113fe19283271f4509d63fc881d08fd08de191800e8433195c59084931642086411b827485c7408c80d86ed203d09d61cc86e112d60d4427f85b51545086610c82371642067403f8329064e3f8413a8a791fb213d430b8fdf0aaa0e0c01982c710920b8c8b646178b8e29348a68645148913d619483271fb601fc7f186eb0dda3f7c2e386391595122e2d08fde858f0ca41938fdf1fc20e9c27a883084eb124c59042199642124c1948327046e2c842618d391fb601fc7f184bb0c7a29e413a8fdf0c2e1bb45eb85cb08d23af44c781d712ae24e447386490432079416388f684eb171c5eb423789160ca41938b21098601fc26084bb064a3e6c2498329064e3f6c7f183251f3609d47ef86ed0c7a067400285af14f2185c11b85b30b9611a475e84fb131e24e44ab864902c61e7444286d30e1a1a44123879f1eb108de11b8a5d229909d62e38491149a08dc13a914c89172c8432b848b114520c64188fd891470c9c1948fe11fb601fc7f18b21118a13a41d384cf1fb216442b8843709ea228a462cb2114262c845248554891712e425f83990916053c2498bb48917122c5ca48a39fbe0f5c4624555864e0ca47ec8fe11fb60c947cd807f1fc644947ef86ed0d3a255c4c783d70aaa156445148c58dda20c634e8956846f122c418407f846e0cac194807f202517862f0894d1236)) (q (ReplayFast.packedGroup 6 0xb161d28a5c84e318fc1ff83fb092212142d58a6a844b0e2445b42139bea40742038ff283e715c45a84187800a1d520a3c633030105064f38aa0819708b442240098c7a11a42d68b12800b001400486568193095458a906a800b00241948327000a3f72041c68f1b1a1a62002c083000a051a041c009164100b6168875280130024193832b18163fa2004c005019244bc628800507aa002404181f30192001428c8bfd005a121c16281cc810707cc00280c907aa2ff40e784870589002600280c90106032c60782710011032e06481870f6e08941098417005b00140648b4302820c940f9808317fa00b40e384f31faa0b1c06588bc858f0c9472a82991ea10896064800501060c947e541f3800a0f4c0f980c908222d841cd80c903e610445b084b908ce12e42dc8b0a843b0c3c0fd400980120c941638f508197243c06588b282ab18f44d1851908d103260648005064a0c9c1e983d50a1e3e8c2e384910a8205541a740c9800a0f541e980c908862d843db81cb043a08942e183a306260d3a064c0c9084200141ea850f07a60b8c11b830a8427001410982f10c36187c49142f1800a0bc2185c005064a0c9c7d48fa11f4a1bb410982f1924a18744a742e3800a0f5428783d3046e089214dc299045108de05a849302aa0d42112c0c9084200145a18009064a0c9c7d48e4d1f423e9437688ef038e2fac48b421988261e3a109c00511ce0e4c46d414789260e641a840b58926051c1ab4083816a020a016c4b917f900261948325005a3ebc01681e7000a0c9419583271f463eec0f984fb0a1e1494293912f1b8a061c2088b6109720c447e981cf1ea20a4c19280091ca9061e00283d281930014628402d819200b4002832b064e3fa41098327000a0cac7f4818707422d841e88327000a0cac7f48b61115205541a6421389260d42101c76306a5065e28788a8830f12144fe40c9805a0bc2040c395081a006c1a885b3227500b60168005081a16cc529402d8102061c0cb802d000a03242068399044a171c1fb85e083e700141ea4197865640ea0c3c399000a1034016801b0b8e16cc00280b501060204194837f00fa032489285e1203902d6242839506a1020e05a829b16c2105c5f3402d810200b405a862e805b020c0f38187010200b420a862e830f020c0f3802d0036061a016c3290102407400284a50192130c646862f032e00b481782fd1e3a40b444e8ed2830f12fc1c08bc708460d3204fc89d1bc5020e194832b202600141e991150103001418f407f8b9646e2002c08306520cac0029012805b171c248857c800b0014016821900fe02040f940919eea1bb47b640818616111c1a38395114a119203fc0050432027c3708213043100160418329064e3d640418327065202040648219000a16a47ef807f0432020c1948327045a08bc8af8ebc80ff020c1938329010201fc7f18219005a00142d48fdf1fb61bb419180e3064a0cac24990fd0c7a10847f0894511ee24cc49c85390ace15844ab850b0d3e0242040c219069a00160418329064e3d640418329064e08642458083064e0ca401685291fc608641ec80050b5e02041b7845f1fb6061c1aa86ed07e23af469c822f12dd0206040832701060ca404f84670c7a095c7f0409f89260862040c0810432020c1948327000a0dbc22f8fdb030e0d541f88ebd1a72075c41284d31fbd020610c802d0a3a07cc1d2818a805b0864016808306520c9c04f8dcb1cba020410183491eb20d3450a8bd709f63f8c7f0829900130024093825722ad080e04081f38432052624981488103020c194802d064e027c6e5821900fe0c8c7ed8fe303e6061c2ce8595089614cc2d483d71fbe1bb445789330102322446341f38432111c1b5409f843207cc0168083043208dc64484c3019201fc19481870b3a11241018a13224a0f5c2f08ddd1cda0b8c04f4323843200b4041843f16fa061a11bc3230106086411b834d092615342b9914e846f086411b849306d108de1cc821986520c940418fae805b0ca41928083064e00b47cd801f046d00b6041821906e600b421f841d0af215cc1a64219843200b421f801f072e061c44d4219805a10fc10c83730106124c21f846508ce15cc4e785b9083a007c5d4437381062c82016c08304560ca419583271fae007c041832906560c945e483271fae0e64192808317920ca419583271fae25441bd802d04310d9e2dc8a3d06ce198a185c54d06150dae1d38218862b06947cd42c7864a45c4781408386d60b1c041844706ea0c9419383151f45020e1928327062a020c16383731f450dd61cd8b7e86d7300c18ac2c701060c541b5834706e7006c1bd4313890a2d82165c3130ada0b2c41e436b862a020c163839906d30de42d9914c86cf0b2c2b6431581060b1c56f888707d60f9c1f6834d09262d8427b82c8858f020c1958327079e0b1c18a8fe9069b124c2324315858e13fa188c5d50c7a13c479c42c7858e105c1e7843f01060c441e782c7010612242324311829e0c2e2a98464858f0cac192813d1f7509d65778b8a827b006c390409188fe1e344134083858e0c5418580830122105c1e7841900fe0c941958fd51f76371425c814f0ab2156c24689651fa2395409e86ed013f049c463409181060cac192830b058e3eec25c8ab881070c940488311058e01fc214843f088e) (q (ReplayFast.packedGroup 6 0x51e738834704f6051c00285030c16134c1c1839703462f0455d89c70e9a1d0c85f81810bda19d4582439789a60e0c5038e60828f00147258e6b1d12095425788230346051c4098ca513510dfe1c184d286fb1be4189c46d14f10b1e70f824d031e0b1c1898e7123ee0dae00289a920de097408980050ef61ecc72088791d090c4e0c7824d1c3e0b1c73883131cfe39d471f860b03460daa189c5a1031d0b1e0028e71068e0c2c73f8e7b1c7e182c1cb427b8b8e2692126c18f1c3e093413d8e87041a3a6458d8e4884f7093470f818f1ce2083418981a3058e09ec1bf43139d0a00147408e410c120e5a163ce851d1a0df4723424d831e39c4189824d1cfa3a3c2408e69058e42fc1c2c87514f10c4e0c785c31c3e39c41898481070a29e423683c5073a182416390a111320da471e439d9cc6390c257839c878b399c74684af0c1217d21c2c5c316450c4e2e18e71049a39dc5918e7b058e428444c8e3e849b170c50a418f9caa0c4c738818f049a388c1c283c51cd10f5e1c48410878b3a747478387800a182c2d88809138e42fc55d90890a060f6c1e28b7706b62c121c2c0151d3a001430585b1177e0f5a126c313031e114c738824d1c721ef41788e29034a35bc023834b1c610936002840d0626063c7388b0d049a0e145e082f10e9a28a473043859d1239ac0d183891006392a126c0051ce2093430589c7217e12cc58242f1800a182c20a424d9ce239ac8fb8005095e2f645ea85dd13521d2c83d8739070e0e141b284051d221ca423b84731d3619e441985c10d3621f4178824d0d49106612884a5160910360028313031e114c7388e250fd2182c2068e15082b12bc363440d9c3a0d2c02381a51ad90f463058a2a831f0c4c738818f1d3a388c73e83d1081a39a2209c389002a10463848a0a881b3a3c00283db1cfa182c2d8880900ba08ac6c0440b93520fce8378a3287a33a7471b8e710c160f447478005002a1d5c2d890891012092402383d7834a36021e8c0050c721dec74c8e490f661df20c7ce3304d2063a0c1c111030509de70a8e1d05c20f5a0c7c005062639c40c782771c3239d473f81a317820ee63a68ab284ef39c470f8005161a47dc4d485b120de202412e81131cc23a0413b82e187b601720c7c005062639c41708e7f0c162f044d485b10e9a41ec4048b0d1cbe39dc1ed805d1aee397c26684b704ba063c49f8ac30802079c84c83f885c339c48fb800507a22c3400a85dd1ce216c45df82778666001412e877b0f6626a439c906f0eda41ec1dc839b095241ac0c084b70efa2a9c0d0819f0cfa17dc91085f9055a0b848a0827687e341a43ed879287a300147388e191c4a182c2d8880907a2385470e83db00ba38641ebc22b1ad90f460028e711c4a182c2d888091c3a0f6c5d38d6d101e45ea189c26906250efe1ee8ac5158216121dcd0811ae90e661ee80430a890e56746837988ee0e32189ce71161a0c4c7348e231c6e396400a83791d0e258474743799c4600541bc83751d1d0e361dc83b711760f0c4534379800a392473e8e8f0c12388c3bd87b306321df474c43198b8209f2189cb0d1ce20c4c7138e291c1e005418c8e2d1c620dd63048a1c863300141998e310c120f6c2d8880900ba42046b743139ce20c4c18c8e1f06ea0e347284375872a12bc1bc860907ae18dc1ba43799d0215247214375800a12bc4d489c70eca1ce485f83791c810c6600283131ce20e6418c8e4d1ca638ec257860904aa17e44d489c7064e058483d90bf077e0eea18cc31906ea12bc1eb86091d260f4472143d7895e0f5a1bace6306ea399a18cc005002a18dc4c8800d06320fc430492271c850fc600284af1352271c39c90bf06f2001425789a920f60d942008bcd20de1db403d8d70863300147318e3d0c120f6c39482550bf2430c47d846d045a0a4c063831903990f5e53a8e9287a311dc1cec22f10c10e660028e711c2638542578e1d0c120f6c4d489c70ac61ce485f8d6d210238442de837984aa2bec3e443139ce20de41898e51071a384a189c3791c3e0e642e6827d06250e6673883791c3e00543218399223e0e541ce8e75079f258473b439d802a0e741d0c389155e29821cec01514360f6c34b8380872b3984731837d1c790c4e72f8e751cf638fc0d18389045e0c4a1c9ce611cce38f4117892a86f3001473883791c26393c1998e530c1238ec12a877b0f66264443c8e5686f339c41ca8399132200541c986091c860de47464393800a26a42d8906f10120e74002825507250e7671e8e4307b601741cdd0811ae10e660028e710666397c73b8e3f0c120f6c12a875711f60c9c2d8908907f206744048b7700ba0e0c01c8d76872f08bc12a85f8872b001470e86091c2209544d4906f072741ac0f38c0f21850e360d18e3b04aa394c1c5c609064d0e068408d7886ff390472181a30c120974193437d84aa18241bdc1a3064d0de612a8af286eb18241ed8a1686e70f74507436f865e26421b5c255064d0da62578bdc8067090c269803322c10d26258825310550d1e1d384d286570cb420743298b9648a42e58819073a2a12193c0050f29015600283e300a90bee31e85c505f50c9600285f886470ccc3df4313953a1d3c5b343118c7a257a185c49314f10bc683d906f02d246a40c042e38c7a120a168c5c10ff50b1e0028609138d) (ReplayFast.packedGroup 6 0x3a4473583db0846202402e87811b050c464ec801a856b203421042859cf20ad470f801b1ce20a1472c8e8f1cd200541ed81b504fa1a5c6c042859c3e0c4415a8e71050a394c72b8609087e42844c48e3a850b006c7388015036a09f4111828507b60c621b7cd750657011c2b143199cca1a5c6be42859cc635ec2b08aa084930efc211918710120c6414282488633398c2b08d7a86230c6473c42b59c3e006c738802106de0ad47278e770c1206d4180cd77008e460421142b59caa06d413e80150042088c7498e451d1635f411783db008e458c3f24285808e0f12113c4fb21f9006e00d8e32828f2134085401f8022139a00dce710036387c111842120de28cc722401b8036007c7388e1b1d0a3904740822f0c122d5c192401b80360cb40a385c7044d09ee2318662844718247454157a0f610820a2d0811af9020e2ba808280fb005c390401f80fa006c0a38e71003e0514195837d02ad07f61e681d98e7a11320abc1571d3608bc8fb818f84a60c920abc37d1c95051603e8e71028e006c00f8e25031e385470e827b016d01f60a3801b062239e200fc5c3065a448200dc01f003605140ec807d1c26394471d8b1b1cad01f67388285002a07f41bc81570c162aec221807d211214f42a483b521e1055e0d18e4b1d3639ac23b822f02ae0c020fec01508320e4a0ecc01f028a39c40ec8e131cb6394471d860b072d07660a3801b003e0514738839d07a2182c2818419157610fc85790bf0aaa068c49583f315f22c1425282b50346182c21188090e5a108483786350c862ca419381fd048e076434c87bb0e1a448c11184f48aab39841c38e8088330cbc30580150842108c8378419177e28cc8468d7088332efc0d28d7887a3392c74481a31ce2094c8fb8326873b114c73887e91c3638741a5800112c22c3470a428588a639c471287e907a238820a2c01f003639c40a28e5b0c160a14726839b884609ee868827a850b182c21190d10831051600f801b028e39c40a2828507360e7473885030c1600545158554873b39c419785030c1600541ce8047145642346bf439d8c160c72142ce970c16108c21790d1110a1be4582846d094a0a144d986eb0e1a1bd21cdc01507273a440298e9a828b114c7388e250fd2182c0a28e1c8703011c5014145869610bc21180010eba461c1c9401b9caa39c40a2801b1c3239d473b801512c22c3472f401b828a39c400f91f7028e387c1cd801b1cca0f6c00a833308462584404805d07010e6e73891f71d020e5c72141459ce2007c8fb81470736386473b80151c7e0e740a28e7a873b11f41a384228737007c0a38567073a005473891f71d160f6c2be8423087a461c404884d00ba042c738843f2142108c4049187002a18f4199824907361df42bd457d9c7a0054211843d087e461c42690a102161df4733457ba10239ca2b5d0890879159e73891f7073a09de217873d04ed158e0058bb68ac3011c2a14145887e42843be401b898618f40a2801b08cd0e5600587ea8037006c4ef401f803e39521bac22d1335007e00f8e1f1ce20e5458683751d160fce304801512c210841f98e3c86eb005473083751d01156e21091f908790e5e1f9842082af0e2400a8157076621920abc15700f90de61bc8e84872b051c00f8e1f1ce22c341cb80151ce20e5430480530aab28747334397932217043538015072e3a2a002c0051781152600287128a8b00143bf453b800a24a229cc00515a514d60028bbc8a67001436d4529800a2b5a287c00513fd142e00289e489ff001435944f9800a1f5a27ac0050e9113c6002884689db001435d40b7800a02da274c0050de5139e0028a7c89c7001441c44c5800a1c5225fc005244d12e600286de896b001458044a9800a29ca246c0052189122e0028a1e890f00145734485800a1e6223ac00508e9120e002858680eb001403a447f800a1d1a23ec00516051196002872288c3001439b444d800a1cfa224c0050ecd110e002877a887f00144e3443d800a1d5a217c005135d108e00285b0884300144d4441d800a262a005c005001510560028926881b001486143c5819a24b21d0c1c300690e4e304805302163882029c0050c1211dc0298a76803f39e400f8e54863b0014436401f863a387c00f827d002a3a0c1d08e6480fb00145718392803f051c18e827d00fa007c31d84c308ce05142e6865b0d2a1a3c38d86dd05ae43221b5c3dd15d10c76738836b078a393c70c8e7b1cee182418e8e3e878b00141b585dd028e39c41e2827d081a182420a8e571c7608bc38b44159ce21824749831d1c8910460028bb8881b0ccc7388e5314360054721822f0816011c8408d7a88170014428431d800a08bc3bd858d0e820a4c18e8792878b00147098e1d0c1209f443785b1101209da1cec4c304a10dae0a38e710d4e17041b58e4f1c32005473b9121072f0abc0e881cb03ce45541cb906f02fe06740748601089a18c21cbc6090fc6213c08542af87b6182400a84e308da1a0c4ed86eb045a0aba1b5c24d028d0d1e3ae9187021509362e08333220d063e37c846d163d051e7198005031e39c412681471d3a388c3058e49068e102c74343479d3a39c4305830b1cfa140c53c846d049d0b1e250870684f712c45824147849a063c7388e1f058e051c8fb836b000a39c48fb877b0f660df472588991d35)))) (q (q (ReplayFast.packedGroup 6 0x14462658f4a89eb0114239c0110a7a2f8a222c5251569104e6a9852521f90fc60d18050873f487c43b8a8486a70c7c53c827187ce154c2928270826711dc5174061802a03e403080d302660e7c81d80d306a50e7e292863f18a2440c1ec8401029722ec55587c2826701040228cda81a7005454d40a7896e0de2030c4cb0bba03e41988133081e441c03091e1002a10743e380a70efa00542308b9f2082075c1f180cb819611d2053c01508c2347c7bc81d707c6032c29c406180c201040228d6319a2184c6704061802a14f432380a700c2000c6da4061802a14f43238003002a11343a884650eda10743d0853d0fee349c61a84b1120e27ac09381d707c628bc028840901a6018423981a1029504ce09991e1026600541cf83e19be20f346d6439f802a11943b684e306db3dfc12e8b0682670db4020804502650db600a853d174a00546008f9286a7000c7c24275968a072a0e2c5a304e904ce0018cd081f32c3407c408187da0202033c5c3163e0ac403340f98eb20db40998353002a00441cf800102f23e8c1f683d50a3e259c162835108da13ec5f48b3d084a111403884d703ba042405c803d038a0c140fd81cf0526184489880f8873f34b468d820d1a862c6c3be8d3d0f8e170c53c90d107c211b45648d4486a71d641a9813306da0fc41cf84f5008a373c58d8da887e308341f8841306d2000c6d444f586fa20bc8bf8f5c8827000c7ae439f9baa0da47fa435382660db427a8353082614441f685c3073d104e198899120050d4e1a98153082636ec7a38045045e102a209c217221214ea1a9c33113223d8c6ea8045082618ec4af80031f49054e1f68b3d07aa170c0a983528a77002c32344f5866204cc4c8836d09ea18ec4af90030a233d8410b8fa289eb04cc19889911a82400c8028f611ff6075c4864413a0120f347b141338266104c0088d4089832acc0938a548977094c25c44198b9e4012209c1331a8201042718f6087e336ec1b48f9e873f28b41ea896706a6147c1d1814e856f0adc1f84133826600542098fa3056f16cc3b48629167a0adc5d641338eb204cc7f983691ba504ce099801508263e8c2d987690c522cf41cf8bac88273e8c1f8c5b307e104ce2e78f61200a04cc1f9c04507990fc63b483ed0ec502be05784270e5d0f4620b8b24879f00547dd43cd883a2ec21e4c04511750f167cf8f4716363e921dacb4708790e76117853887272c6c6f7436d961a0db21bcc25d09150da6022837c86bf132c81d422386d239e20a2c369000a39c41af8e790446108483d836f0b7638cc2eb8e95179a05121b7ce330bb239921afc35f1ce2001470f836f04460de21bec41d14c10de62dd85b30846104c72a85ff02890dbe7228e651ce200141af8e1f0baa3a5412a822306f50da60028e711c3e0dbc2dc85b306d10dbe11180150b76108c5df814486bf0d7c7414369800e3952107c6e1041d0d7e002835f1c3e173c74a85d11cca39c473c8223095e0dbc72a85b306d10dbe2dd80150b1e05121afc0050ba638cc002835f0b9e3a521afc0050b7216cc0038e71000a387c72a82230ba210f421f8421215e42848378e4504aa41ac0f383f1045a08bc39a8e9286330b6c4f04227880e011c113401b8d9211d2002c01b017a0012188c5c70942134c1ab838307b20f22171c63b0926119c87e84c10976144410582c51769089e11389e084ef12bc5a6405b80b61172124c9f5154108261178324800b001472a41d9845e14ea002c1d9000a006c0fc8e71002a09dc11187ca83b307641ac8005003639c40fc824883b3387c002801b1ce227640fc8d75008e398c304915080b742fc21f4005803600140ec805b041239647388e530c12108c8738bcd032a35ca104ce7104123a541788e968413005400d8e7104123a3c4b08e87036a360402386c48413088c00a84af0846439c8688bcd08ba082474181b51af908261c48a0b07620d7a02dc1d9000a006c7388e131c46016c1788e2480b7387430483db00b635b427081f5054a0a7c04441d9862239920d6c4b3127901760098052800b006c7388005035a393c70c801500ba39d40ec8e5f071222dc0fc8d7683b306b4727801b1ce2076473f860b1cee082402381a51aed08261ed80211c3200544e641d9835a006c0028e4f1c3239c4010832f002a44ac0d38d77008e39dc3048c0680bb01747388e7f03f235dc0238b9680bb0054738863b1c7e06d46bb80470412397c73b860907b6076402e42098bba00843fd8209174106b60d68e54850b10743e342499c3a38544568d6c835b06b4002801b1ce247dc124915101de39c413bc0471af909261718276844b1f0c52581fc835b001472a82491ce2006c0d680150c7a0ccc89581a705c60c64112896105090c661b78e62849339c400d81ad05c60ccc31e912b036a17041118015049106b670e82e30c1209da002c01b1ce2001418c8e4f1c3206b473a4301808e0c720d6c015035a0f3c72f41ad804239dc30481ad06010cae21f844321421d0444943198646006a112ce811cc608946bd4285865635e211ac04722a108261178bbf0fc9001600d8e71050a0c440028e4f1cbe39fc3058aa11012082473b40059caa0c441428e1f00363a5473891f70632001455088091d1608261ed805d036e08d46be4005800a1ecc71e8333131208247334319a3ee) (ReplayFast.packedGroup 6 0x1847b74413802a3eba1fec72f01d50fce40d87b3102641bc55e816115310f862a786e2873b3e8430481c4872703dc00a8393073a0f9409e8ff31ec228cc3a68b811ff50e760308b0d1fb90e4e00a800100c20f8428283e509020e741ec898307250f965868fa287c300541e884811fb90f465868f9a873b0c7c7d143939f9612047fd410b8c12042a081c5ff084503de081806101ee404c8f1853d170240fa170c60905c10d3e2e7917c81ef040c03080f7069d07666fa8db303b2380a1a7c34f12e201241dd438583ba03aa1a7cc011b5504d625782770f8627544d8850109fa10b426d813481ef040c02289f70892202c3b5834f073a163c20388b70a0a03dc1c984ad17220f1c1db8433008a0e1465583e487733f143958fd0873b27e40308a6120390d3e0308103008a27dc405839d080e22dc282839317220e0c1e383d9076e11b419b8fcb0b860d3a1cecc011edd0e4e28289bc8207040c1c98b0d1b990e4e030810307260da45868fe48727478c1c98b0d1fce3d6c304848300362efc3f588551fd61eb43e386370d9e3fb4085895f1f390e4e7eb8f69065e302400d90148207040c5868dd282070184022882f02060da480e8393209d040e0308b0d02050e4e30484228207040c7ee83130c09040e022800b1016040c7fd8d9d1f45040e0818f9a870b0d7c4178a61209d0db62ea89a486bf0f7c1af41d9834607621afc6090f71032e06584608207000c7ac409b8092011489e408184a6122a030c4cb00c1019e009831c80c301840338ed880c30184081852b22962bc404d81b080c3132c0338061010205e41af8e78810306c403080670102132c6788d77002200fc198801b079a0df473d8e7d081e39d2081c06100ce132c73c408180c23912033c0670102452c578852b06da026e15484711756026c035810286db05e41afd14b07de14ac15484710faa21ac0fd40eda29623fc0358baa810303b4033835f009e0204732435f81da39540478e4480cf06c403380ed1c3d0d4e31d895e85bf12c415bc253144e043c3ba874d21ce29420e2c32502c20c9a069c25510b5019e3ac81b101a6019c07681c519d201e467c863b12be0db467941c581da034c675808f19d1034e0d880d301da071401f8d7c838b004427140d381a606c629582a908e22eac57e877705ea1b92069c01100ce03b419880d31ae200fc005837d1c82170c88381b081a7004403380ed066238ec6b880d3007e390400586471c8e103c0d8cba51c91019e07682df06a60adc1af81b10022019c5e98cf3163633da0d8c35f0362094c0e288430ca233ca0d8c35f070a071412981b11af10e1601f84e2838b0714043435f99da35d4008803f06620f3400d837d1cd2399c2078e6086a70b7c1a982b7a2960fac295847117561f5415b435381da391216fc35315e214ac16f835f1f450d4e0768e5505bf0b7c00a85f085bf0b7c1a9852b15e20d7c7a34353802a2bc4295835306bf105c15484710286041a1a9cda91a3600fc8a583d915e214ac226875106a6259408491ad00c50d4e2c0906485bf03b471d80ed1c7a33a40768d71007e005407683310016191c1be8e471812390215bcafd0eed03e612a84b881db03b452b80f8841b073c0e6821103f60c0c37f408181021392076c06101da3012043c3d1010d04ae55090d121ce12bc43f40f980c23aca043c9ad0ff901863ac84cb05be04ac03080f9010e005415b8353041a37a21a9c0870002094c09383cf07da2cf41ea840109f610e40f381cf0526455a15bc087002a054c7dd420d9b7e0adc1068392810f37b402580450a86119422687c70ebe1db43c28253024e11fc26280d1033e079c0e780870526100483483fd0262023216fc12b09963dea095c75901f20e1403080f902563d44027c3ed167a013c1ea412b81f2034c7c280f900c2005409583311f26441c207835f1f2104ae35e8ba5095e1dd43a689f706a6097451b897d127e067c43982df025607b433e8791113e1c421c2cc0104a612c4513874d0f6606040b0906686bf191c4fb80cc80c31d6403042c784aa13c2138c1d708e9018607c8061058e09c41af8385073a2c6c1dc8ce119b214942d443b98346049c1298a3316361eb43d287730e86132c58380d11ab23b9426983830bd90e766a9863f08250e1627a8cdb06db12c44488a3286bf0b1c692435387722e92163c041002209c41be835f008211ca138c2c70662170c883835319a2338c138836d19b10d4e16383310b86441c1c2839d07c20d4c6ad43e184aa043c3b98b06873b09c468f4385863e29e41f3846d0bd227a428f890a86db2ec487390d1073d0b1e163804100220cc42e1910704e20f8402080110a7a0b1c19885c3220e2e946008db6858f010400883310b86441c1c2827106da0f3400d82c720990db6008804108ca1db419885c3220e0db2138c5250c7e31441388468858f128416384d3100a0e0c566890b1445006e20e87c7045e006c38f43858082004429e881b07090186030833107e6369c669801100820df41e68dc11b92103c6e3839d1b850fce03080f907e6144468c8d31024e094c5198b1b0f5a34d43b980d7094a12c442b8d2e8a2300442738a611e9a30042658fb687e701841f98d3289eb12c40938a4e87e7004403080f909ea14441f9853b0662103c2658fb9073a3ef229dc4cb1f7d)) (q (ReplayFast.packedGroup 6 0x2ba028c05100fa3d22028cb0d1eb201440208d1d026b005c34080ad015e03741d0405188a601dc005882f0d9a206c3d0838316de3dc409a8f73069e07c40ce89c5038601440f58d1c848b26047b2420f848a2c34107424d87ba43ba107c20f1ec5091628280490c6e0b441a58f5e841f11dc302420d83ae0f8c0654135984a308409a420b914e14f41db81fd10361fac22b835b16c507ae340887b16f507a6304820083b3100c20484db0a19063e1548471027a2eaa0bec3c30782433a09ec18d150604c427d82f30c2219ec23687de82632d3c53f818c825304940be411192f63eb207bc407008e0e3400588b70b1e202c19b878280c711843ad800b10aa18241ef81d70c4a11d4031822f02210216129808481b70aa4238818d1506148c0a140d1937624fa003c061000e05140bc82a908e22eac106821103f60bcc541409f855211c40948baa811b1ebc554408589620212003c08d01ee18fc030817901a2005400880db000e04c409e849308ce129404f413d9b82371c58d8da6826318fc5208dc11b4e370c0d1838a813f337c1718b38800f18fc6ee8dbd19ae124c00382e308ce171c6f284a5013d036e0688015011a03dc31f8a891b890346068808d01ee18fc0308131027a012420e87ad031e036c00385c703b1063e31f80490ac610743d68db1146637ca09ec1311bba068c6d58a3316361e946f185a11bbe27746de41319bc2012431f8a89027a1074098413d9bc2012431f85631bf504c66e186091541036e6d38a331b81034606d8015011a03dc068820f079d03460688011002a18fc6e78dbb19aa124c00382e308ce171c6eb84a5113a3752068c0150c7e04c406883ce82632a246dd40db811a018406d8b0d1b52372c6e78049034611fa06dc0f7011a0184586863f1512372c6dd80490ac63742068c63f0489023602280f70c7e063c06d8bf7011a00540688131080e04f424990fd08ce13ec28d84a510be0b14136413d880e049c1298c83094a215c7e28b1b1fa104c607b818f01b60234068801517ee011431f8131092643f423384fb0a361294162813d06a20f64093825301ae1dbc3b8873d0f560f2c51986091fe104c60938b0d04a60f147cf88571466129433b40d18c7e2a240688407024e094c64184a508d613ec00a866d1f9504563a687b30d9d034600a8b0d0c7e2a247d1408d81b6063c02280f7083a1e8406881150b1e22dc252838310ae05241dc863f0b1e129423584fb008a101c188808c822b03dc0c780db01a22c34022846520de044e5198ff281a3011422487710906202c31f85dd0226101c2c788b7094a1354233846b091213ec10583c7085202341ee83910ffe4614093825301a2045423f408d916e101c02284650ebe11243b8812704a62824068840b011a07a40984113822618fc0228449214207ac2b1824d04a21294040424d8c7e2a247d3877d049a3e920f5c113161a011420c85dd0892428413e877d22e9044e31f85dd008a1124850848304aa2e0443c8a1b0ff6029c7fd40db831e03dc31f806101b6005400881eb04ca044c0938253052a28cc58d87ad0ee6035c252846710ae124c7d842959f5a0b8c6a5411383d618fc129901d02262c6c3d68773160e3ecc520903284cb0f4400385c7027a3f6458d8fde83d718fc5448fae81b701840c7804508ca41bc1b48045031e1124850877100c203dc199826506f20934883812704a6020423f84c50efa48840688545095606840cf81eb19020a5406d4379814e40ba132c06104c90da6519901c84cb020425282511fb9063e02280f70c7e063c1ac8417080e0da400a801104ca0de42528f51092643f417184fb14ca0f6442f43798c7e119c2498f5084cb346424990fd08ce13ec1328d6286d3105c07b818f080e18fc2c784a508d613ec276431187ba217c1e384a51002119c8448b2a84cb12942c4418f81ee0ccc0c780150022466431f8f471a36124c00382e31512119c2e38f651eba129444e8f62841f124c107418f961a063c1b48f5c831f03dc31f8a8901ee0ccc8cc806101ee063c022863f1e8e158c7af418f9eb2094425284c306f23dca07bc06101ee0054188818f1bb636fc6d682651bd2068c6f5838b84a60e2a132c32d074e170c2698deb1bde1824117832504aa441c6f8418f88560c4407b80610726063c132850507e61014304843f217e3262202c405086737f458d8df2880b134c1c18a0687e71414196831f14f2170c1ec846d220e265c308860907e637fa132c4b104a610146ee81a3163609941bf8de2880b0e9c53c84d308da20a46f1418f802a00046de8505080a371c117818f170636f2202cb89171a36f43218b83080910ae1888db2880b27444f08421049e10ac202907b0a7e1cec0b484a7227110b62bc8a7a879f2c346dd4311886610b407b800100c20f3c22684730902101c1889047163640ea188c3110917182481f4481a01e068c1298b1b146640543d687a509a61dcc3a18383160e2e7477285ec88e70cb42e1831f074e441c1ec84d308e6101c24089d7208512062038127161111ce80a9017045e095483387c10eda2c1a226c061089a2c347eb8fe514661d345c08fe6889b0cb403085c309020e9c8838fd709a63fb47f388c104aa182419244339ef610b61c980f30726105c09384b104a619fc06b81e70eda073c3e091aa882f) (q (ReplayFast.packedGroup 6 0x3ba476c84731da6016c1eb8ee11dc6014c211842f068e3b9a0a3ced908e63b4c02d8eeb028e00041d041479db211cc7698eeb0a06016c1658a2b1dce06547748ee312c2108c55d8ee1230e051a0dac1951dd2016c2eb81b508ea004c00c8d010d0214bc0e7825f054a159223ac4731da6065477481f91b1e011c3628ee2836b06547748ed908e63b4c77581f90702363a0caceb308e63b4c0ca8ea9022a2e04771419588e63b4c0da801908ea003c20385bb032a363a23ac00108e63b4c02d82f18b163b8a0dac2f11db212bc2398ed300b6163c6c781b51dc2258477142f19db211cc76982f11dd511ce7598ed900b648cc0478ea888d727dc5d244658d02022629781cf054a0222118c42308ee08c451542b788ee01520f4c3d522062dd4874842480b73aec76c805b1da601f46c7840703d23b8a02dced91d663aec02d8d8f096202f415b8ea880b73acc76c84651d52018402d44658bf607e477440a18b2e0282183c21d03cb463c0f281cf060e0aaa02dc05b08022834100405b8962440c27d8a0d00b5118e4da846d0df50c3e181830f03f641e222fc4ff0d9201d213dc5c70c6a1aa413d445781da06c2156c3d3220614844d64169871205a207dc29901f505a6210907b02d22ac415642dba43a108a112c00b101608942688eea83fb18f40fe82db0f85113e24b849d08c6113610c8b2488931ad483f8593133d10ae21190d10962219c100441f8926261c0cb841f0a322cf41e982c909ee26b20aacb6109120552214c42321ce461c5b844198922171c1328154882f03ac0ee81ca8817011c20144098086019a202c04700863342201c257096611245e889b086df0dbc00243a18a060e821f9c427039d0f461ee87a885a30aa42388bab231e41cc38082d0879f03142ab80be86a70d4c7ba43c589d22a4427843c38c0e408a1e0d0190c0e40421dcc6091f150ede3d98a8e8757182c82543a9a3b63ca21d0c60b13c61ea2126c01304990e763048f36872700540098cfc87232a548f3438da3a611221c5c0430d890df68bb8f3685970b2c76943799e6e181c7a042458026091210ec1cb039a0b9c10e868a86d3004c2714367979635321adcf75163640d21a9c6071ed90d0e022829909510a161428aa6866f3a7c0088d04862b34d42998d308623095416cc32715220c9209dc25502750b560f0827521ed071612a81c4859f078441042ad8ad60d0a139c23b22b907fe2b18ee281cf07fc16a82ad04e6039a166c3db13090b2e3058eea85673f3c2948fcc80ab004c02a42958b660d9a143c30513dd09b6146828684cb0f9c159420f8ab20b2a105c9b70bcd00ce0198546832f0fac0cb41a5808624b20c1c45f16b5001e0ae80068223004c42240518c163d0201bc2570909001e01b820f02220144003822b002a082a01bc20f002a04440038037011a01f47dd40c18056030201bc007045600da09fc6ab0cd100de1078011002a060c0888051000e069458d8017210201f44348d2f1f7a1a0405680af060a037424d803722a60eb409f844e841f09b40288111207619840c1c26d0222001c0c1801500fa3d2a0c1c05102223ddc03081831ed1082e03e8fb683af141408dc24f111e2742088c00700fa046c08881d7002a094c5c281c483af082c08880150236014403081d71f59082e0038111002a046c0308315161a094c1ce41d784a612c451987ad0f56434414a41118222075c0c1c0610305075e08d811104ee001c0d280511fe5044608d805100c2075c5868f9b022230040a241d780c2046c0eb897b03db000c0a241d780c2014480e411b800e01f408d418386fa25ec02481448237046c00a8f508237001c030811b06fa25ec0a2804903da082a08dc00700a201847b58f4d030634840eb8f5d023605141548bab16f607447c183db01ba09920ebc1a5000d060e35e804307ba107423091a710a61d6c23b8f830c12075c1af81831731082e0d28f5883db068c7a480150712297c3f5884b05b217ac7b6860f0885046e00a85050092082c1078b4c81cf1c940f64051800e014423882a91756420408d82cd0b7a109c0739073059e0b462c186e2859b2eac23882a9210216f408d842700620b3c16686e70a2e225208dc01703860374074803507560ea404980ff020e046c59740e9838622d2073c5c103ee1a9c07381c302a2199421340e7869e039c074429590ea04ba13bc4bf143909ae1ee8d22826b11dc4ed4051800e09ac028822b0022005403e81351a5d09ae003807d04d609b6115800684d70144030814504d63eac02486c51f7109ae0308051202601840a2804900a210743d687c71ef6006c367904700161fac20e8853207e042c8244265802e02b4311826a84a318247fd42458016202c1ee872d158222ea0f5ca3f08850146003807d00a2001c0088015026a34ca028c05100fa001a028c05100c2051460081ea841f012429e87eb10161fdc28283bb243625fa0f8c46d175d07ae0f5805100c2051402481f1041e006c7e8420f94322c3480141f18c6e0b447d1863705a20124005880b0ad107ae030814500a2300403083d100a201840f58b0d1fbe184c7ed41eb8c6e0b447ee4051800e014400a801100fa04d468c405180c205140038051009214140f58b0d11723d1c1a9824483d71414024820f041609dc362846d08ee3e347c78b5f16f2) (ReplayFast.packedGroup 6 0x46c7f443378c12172c081850b1ecd0cd60cc85cb06d90cae81b90191fc60ca47ba407780ee0ac40cc43218a420a8c0834307839e076c168c2a301d50a867ad8503054246e468d42b1863e043403483208543010c57a421f8b9e087a14ec3350721033e30480ce84f7164c13d429587260cda142c017071909ce19d80628033057400c41bf837e09ca077c0ef00c503c651f80f084cf171c22d84a115ba018c18782b107da0ab4183426589ce02da0abc157151902f6023860b0179091e14e8cb083b312c4873877321a227ac4838aad08b2076422e41fd87ce0fac2f48805029d07ce19986390b8e12442d485bf04ca065c14a81f30a8107be5b5841e836f13ec1e341b389120b220ccc0530509063e5b58b0d083d05f650e817d13020ef44b6413d827a401a0a2c60d007e102a09ec60b1fb9018e031801900a503c63f587f712c502f62038462803303c400c80bd002a3712098c1030b6a0c62078c3232466006403180f1017a00547dd8413080e000433980151fa903c60318019246602f407881310bae1192098c413002a2e140989049096e0922098c015170a12c412440f1802200546994019864604f46d98145027a02f4031818f246637b438580f100321144297829d08e500662eb801906b2110c3a081b303de07440b2819d15da071c23940f18e1606642e981b701e2091c00c8537087e0cac20a90bf045a0a4c0e6813122b62e8c13341998e1600641ac84430e821efc2dd81b303de07440b2819d033214dc133418f827a37b424b8063027a051491984710cb210fc0fe90bf0c6e063c168852f20e610d415041fd9756074422187410f2608bc0fe4145827a018c0a28d711b5a0d649198dab225201244b644ab87c604420a2c497027a48cc0a280031bd9125e05e813d1b890dc63038f94841b0f8c03a413d864604f47bd813d00c648cc1ac81ed894e06be8948200827b48cc09e81af008e404a0d7c439063904f6919813d008a05141b8803f008e00640f6843f065642fc116820d02622b4414982a3035e2afc20a420d808e125a0f6cb6901b60d9a09ec0630016206c91980bd063a2da41eb81ed01ee2eac23882a9027a08320f6c0bd24660c740f683d6841b40941068bca890b011424244a99ee2182c7cb4353a3e60d4a253c3b91edd11ae2358e4480b312c402c449da42a3e5218cc407008e0c64124449b90ae27ec21b440b8816358a24bc03f1a9d122e203902c87df06c48a583ef15e214ac34082a90faa1adc0c24271807e09c200dc03f003505560aa8008890b00fc6744395872a2dca235cf7b08d63e4a02dc44500b5120e0018dbc88eb101c26843d18c0e3a2a1b7cd77008233620fec2771bc5018e1b78b0d00c607f2102c7df040a2d3a1b7cb0d1ec22c346e9832308ea2c3491983d11fd200647ee836f002a1c847d1436f80321efc2dd804702f22efc14b800b0f421f1c1b7881b1126045c4d590aa87a32c347f48b0d24663f7423a8047161a350405e83d11f451206080899912c911fe36b871e88eb2c3403190068817181c6b542a18c6e0a82201c015002234b20acc52b22960564082406380c62c347b0435f807e0114676406380c60a165868ec4825300fc5fd4089808a006a031c0bd0646018c5868019180a04a46dd8f9d1f3634b400786810b76036c0a28505024e1ec40448fa68253006460280151fd2000c0a280db08e20aa42398d3919aa102c6a240cb858602fa031c32300c62c340658011003230146e58fd7007e100c001847f1fc1032e9198f9a80c72c341918043075e004403180cb1f3a3e9c2598257050a2db414981290289032e1d78475028a2eac0e880ca80c7010c00886bd09023e741af80631f410d7e008835f1f4112061d7847508ff051423882a908e5032e1ee80430022032a23ac0031fd111ce29790730232197c0a1420d802208320fec1fd1d8910e62459012883340bc304905a84a309447ee43d7970a3eba1e6c67d0e72108215dcfb11f5a0aec7d943c1802a287215dc4af05750ad62578969064a192415a43ab80162e920ebc04903ad046e281811a87470eac1e043a1818e152c44a41b3974645a40d9803b0e8a13bc4bb422593e608921c6c0ad00690bc67bb8f4b1ef2157c68f421f8b461ab41d1821e8597041c61b8100825312cc1c68129130108962b9852c83ff154429640539d66014c0fe808d1c3e0e847698049066607fc8408d8f0f7e101c7548253024e10e464181e7094a073c50282931dc613ec87d41ff83fe363c02981fd011a387c1d08ed3080e0124887822483ff014c0fe808d1c3e0e8476980490c7e01f40ff8eba83fb07f400083a11da60f346c7840705960bc475d42cb87423b4c1e68d8f080e014c1918ea91d660b2c0a080f91dd107f60fe83cd8456014a0fecd8f07ae3aa41d08ed3080e011c1658eb300a607f41e68ee887af0c8c02943a180a6132c759805306660d6477587590f7e3aa40a382531c3e1214771434789f6002212fc30f060d06d61f48a2c80b7106402d41418c7a124c0a08466832b267c0e74141894a05020adc5270011016e1ac85c700b5051e293888716862dd4212859113322dac5a0405b892218e42d48541032e1e9c28c84cf09d60a52029c4731da63b6402d814700a600040098d011dc616941a58e1f09f6056a029c4731da6443c0da8ea9032a))))) (q (q (q (ReplayFast.packedGroup 6 0x256586801b0b9605cc03b85cb04a2123203bc01b000e014c057801b012a050407080771ef503862e5825b07d603841b640778b9601dc15040e18b261132057c0af012a3dea057c01b0b9600cc057825b02920db2057c5cb012a129c15040958036001c029832d028202bc007801b0b9603841548471106e079c04a8427020e08ec27d915f033a0a340bf80c50f5a11b486886110872061a070c5cb065a003c295914b15e22dd41f584010836025c10c89790bd2041c1c180e105260a9c1ba856e815f006c00380530282006c2e588371dee02ba0c7c837037e044c21383fc8283006c00381990b9605040b9cef702e6164428f883711021f5407541738b960bf20a4c63b0b22147c38c8a6a828305040a4801b000e01dc0cc41498036001c0cc85cb1dee00cc00d88371102052407541418036001c0cc85cb02e6063c0a082a11b59063e00d80070332172c0b982a11ed105ce00d80070332172c41b80331dee2204075814902e605046f683291c09050600d8007028206620b9c01b000e06642e581730622405a0b9c329205d052615285cb0c761c6c37486e30e0a1ada0a0c5cb0205046e0f382f880ef10e425383290831006e03b807f00fa006a05accd51ba235d419a8dd88037006c03b85cb09260d5456c844717ae046c58681410169046e0c7801a816b052405a84470235054e18682c902460a2406341418c8a1e8c1fd411b816a2b6c1a6407783320cb4840811b003601dc0a085a1161a07f4210906f02a605cc0988f6514523d720b9cdb7145236ba0a9cb0d03fa10fc850842120de054c519838c82a71084837813101f228cc6fb411b865a420403b814100362c342d081ef02361084837907b0926054c2da846721fa2c5c2b884cf0b46280427b87df15b5054e58685a102a6124c8a6838302e60d820a0c32d2102006c2d08077028207f431e90fd09f62c3410182271bea380c58d8db2840707f419b8421087e41bc850838d04063d7c7b1834909fd080e21f90a1072e0e320fec6090c160c7c8f94141865a42040a041bb935a28b20a0c01b161a07bc2d080770236054c0a0842120de05ce1098a332251054e1e38fd88237046c1de860706b5046e1e1901a80ef0c2c00dc01b006601da05cd1f323ee14144ba4077865a420400d815d00ee172c05c811b20224114305848d1ef1046e00d815d00ee37ec05c8b690036057403b902520ba011c2e5811a8227076c0dd8172817305e400d80b904b60c240ed83170b9620dc77b8b0d06da272c075859321b6080a05cc2b10037044c3ac811303fa02e400d819912aa110c3a083911aae0044211855b02a6139c6f441539aa63554303855a825304a41b740b98226054c0bc830f0172097a00fcf7d1f02117c7bc401b8226066400d875904ce116c1f584d30706171c250862902f229e41d282c504be1c841568521005610042c080c5020e08b4149832106c208bc2118443003e1ecc52f82290022346a117c60d081627b41178ff886431fcc83d90a104521084306840b045e3e1218fc39320a9006e08987590035080e35a86930c820caa00dc113003607f61f68b3d07aa30142b980c10b3a02cc298811709ad03062b98a010bd230ec06083508037044c0cc8179061e097c58680b90406104c00d40b9874e0c7c53c81fd07ce1264290804d055a16041908107020202e401e81c306b9006e20f80110ab63d740088dcf00363fd220fcd1b1a7a2c6c6a144138856080e20983370c0e080c0088d3e88270e8c00884130c0e107c04286611bf1104e209808508650e8e1d18d2305be337220fcf89045e1a12209c685045e3e0a1d1c6071a560b7c672434981ca2ca2101c6070dee3d7c7fe801b1a7d07f62e181fd04050c4e0208058845f00442738a60803f34f400f8dce8227044c11784a103320c4c1d18f6914f20e5c807431389a60e0c2508f6f17a63f7453c8313203900c601881ca8227066411781130746128453c8f7b072e40ea089c4d3070612845e98a790692140c3058421084641bc8688b0507e2281c08943f189623d821a4cf95200e415c189c4b104a62f7a117c3f1033208bc80941af835e3d62117cb0d205a3dbc7ee822f16360d24189901c87e30fc41d18b0d1ef63fa44618c8687e3066458683f10c1610fc85090bf160a12c4801877d1ec10fc619690811c0e2c34803840716d208021e3cfdf16363d621decf6d1636409a1cfc2a3150e037407543939636417a1c8d03d208a0fc46ae438d9fea1df47ae43379ece3fe458d900a80ef01dc0cc807d066d0d8e0ce818686af00a4410433780660cdc18481d104b60f6470380751c050cde03e83370e16142c6d6433780fa1c2c19b8357161a172c2858da9143a000408d43578a1636aa19bc70b066d0a8621082a1087d0cee2468f66866f142c6dc433587be2612150d0bf20f62f3a03bc1790332172c03b8335161a00cc32082a10657176c3d342a18b960cac303848d0c0e172c210843f20f642fc1508f591ee60e7c7b442a18c0e172c08182a086570cdc195433580ee066419a8363067600cc2e5883711023bdc075835704b60c5c86d90e106da1a4c2c986b486af181c2858f6e85fb0db417e8357093e0b121b6c3eb07ce0b14368436380660cec2e5883720620c2418b81db1dee272c07590db0d260d8c35a433b866e172c30480470206) (ReplayFast.packedGroup 6 0x312c6a58013145e11b45319081094a02046ee407980363d4400d820280ef2c3403b8f6100ee00b458680790456374c016808d23722c341af8d4104a6025203cc01b161a3e8c03bc02d161a01dc03c8f6f01ae08ac89491b91f0a0dac69240d7805a01dc03c8f6f011a46e431f818f080a2c34894858b1c860364692407984c201de016808d237218fc06b807900ee08ac0918df51afa03c466f4123880e048c741836b19e9048e0d2858b1ac6036600983dd147e052c40581b680ef00b404691b90666063c88981a501b2381403b8cde81b3101c2c5905b04aa02546b1407981ae00b45fb808d237220dc091817304fa2c340bc807901b2176a0b9c49515ed04ee2218a3f1a9d01e6016808d1ce246e4199818f2226026c09d8cd71bca004c12a8078827704ec12a809506ce0b6209dcd510026106424340d7805a18fc06b822b0036371400d83d7063101de1ee801302760b1c0e8822d00ed05661ed842881e3004c078405d80260eea016c05d005a3dea088c485010f002c3238f9080bb2c3402e875904ce00b40438f610b8a17240ec410f9a420a9c693408780ba006c8dc8837010e151c1218158810f00b4133805d237204447b0801b010e36cc242810e8223099c02e831b03b646e4198802d003606fc889888b1396021c0e781e7022218dc2a382430fb21ba40ce85ef09f605fc334813383e21eb2088c1111a363d7c7b181331c7904466928db3002611aa02ec267005a084c08885c90b8a017434081e10396079c213823b094e0d8c0b84111a372063c146805d0cce090c0e881111a363d7c02183dd03010446159860907b605cc21e8d210086044202ec28d0562346c7af805d1ec50ac615882b39a460e647c142b18c1205cc7c382b71a410a367ac8f6b1eda347400983e3094e282a109c267005a0a342e282b10566084c6d442b38b8a0a240f08bab05663d7c2d28e3c8567011c1dc81568513030c0fe8f5f1ac60a247c142b18b8a17247ac8f6b1ee20a9e1c48b58851b099c016828c81ab3e1c06a8d20851b46e48948f6f080a162c7c54289880e2ba20fec4050c120a240fe8da88513055c0338d1a84d7101425391290ec2162c13542779eb22b3c7b94267805a098600d8f50845f049c27c4157880e0c743b0833902ad084e6d881fd82e636ba0eccf851f220fc442e410f9f0a3e44692838900260e52069c3a90971030e1ed83dd1ac500b6586802c80f31714278841d08c208b43d6915d02ee06740e88abd205212ac6a8402d803600b403c8f9d01a63f5c129919d1a76030c7f340d3805a01e400d8f9d04a646740878d3b146a034c72f4079805a01e486c801b03b208bc69f80130086138a0ecc22f1f4106060888609087901e686c802d0302006c03c85c90a8e090c41b81591fb901e604780788303006c7d1407984a2044a016d0d903b200b400d81fd00f20e641178d5480f300b403c81811aa507f61178fb883b3436401681d903fa0e246ab901304a6004c488810e83fb01e4016801b201e094c8ce810f1aa628d40698e7483b300b400d8fba830300b403c90390187010c00986c4805b00b431b91c50a8e090c0ce80c282b33014014882101a70aa40ac40a391160fca03bc01302221182016c0790d7a006c0bc802d099a09a403b80a3075e094c258919d07f2099c561827707120cf45b2407782f209a42588077075e094c8ce83f903022b0c0ec8fcf05663f341d980d283b318241ef83151a6d01de258817904d207f41298a57057624047d98c43188e3ec443987e12102076403b402d80f2084c016826707120e640b9826084cf094c13b82db233a004c3048d5e84c3094c5ac919d1ac900b600d863b04a646745c2843f064a1dc485090bf045a00b2117c6090975084e03c82130147028c25889948147023c80f825301462dba113ca3901d5084e00d8a5704070f5c25d41fd94ae3eb20b9c3890c1225843b2800102e506067e48fc71f86095430482b481b320dc06c80e081ef101c07b858b0026358a070c83711023bdc07540d98c760a9438d80e081af006c7d740d588ee0dca061c25303021eb43d5877321a24284016c4b101ae035488c845d133a049406c846d09f60a4c06186e7020e00b20ebc2ed20fd06261d8867082e714d422a834a829337dc82982e12041044e7ef8fdb056e34e2070c3e10dd102be06380bf04c2128c1fb88a10d2901e635085c5106e46e40df801b031e044c07582a5015e01e407081cf03ce021c7d1900504aa350483587ad0e9a3fa4009864709ce28d46bf40e18b8a46e41288fa30622027e8048d451ffe0adc7f64079837e171441b811301d602bc152818f01c2073c0f380790292095483587ab2142027a0a4c08f209101e600d814900f23eea0a4c01b1b920b7c7df40e1837e171441b811301d602bc0c7801b02f20194266826901c2050412a83110cb210e42578819158e11dc245414188321232070c3d7091902be152863b22261c6c3748a690dc615741d0409f93821b5204ac0130789021e295914b15e22dd421285810b222d0203bcddb08ee36f200dc01b000e01dc50a85cb033101de00d80070332025400d85cb00ee02bc043409580fa038403b8095077202547bd85cb015e006c8dc840502f2075c722809f09f6145c29189d1029e0f640c44077812a01dc7b040e1812a3dba057c49915b9)) (q (ReplayFast.packedGroup 6 0x6c00f8f510036007c016809f80f212ea04acf571e9e13fc7a9407994ce3f2a026c4071f45007e016801f009a078403c85b70189021662e802313a501e68dc804d803e01e4016801b010a16dc2e28b0d210204a402680af00260252042c01f00f200b404f8085015e004c0208094815f35743038d54813f01e400f848d1a3e07ac71f409589c63e043038f78810b39fc3038e76803f01c40578095003d01c63158084803f01e40168955003e006c58685c500f201362119187097601c200fc01f00f22c340168b69091a09ac7b4401f82f201e4586802d0036007c2e2804d12aa05e4211918701a601c200fc0af00f22c34016801b1dee0c6c05a81af12aa079c27d8079005a061c0ce854709763de468f83e3003d01e65868078810f0aac86440818026107203cc0810c5646e441b8087010201e401680c9084e038484080170eb2073c14982e9014a0274200809f0a8e090c0178820813f133416980b9027a1cc40d6809e8173080405c895d01b239c2064c23b04da05d2043c0810c560204042c8371dee035a040c02d010216dc042808703c2031600780c38d1a090462e802902e1021e04280810b8a172403c802d018a026c043813d0e62044c06189d0810f026c043870b019203541448f72819303dc0018e70818b03140478e3d1a363d7c7b38a35016d0316047810f08563e4c0098685090a0eaa042c0af010a02560f089a10396313410a8226810b02042e48079005a006c04a80c5010a04f4210809f20de29640884085818a025404085c50b9201e4016801b0222079c04280c91f261f4c25440c98842108c83d906f1012318449f8148810b12ec38582530caa0212062c02d018a023c6d48d1b1ebe3d9c0098264818b02540408079005a006c08881e7011e10ac1d186851f26004c01f80d0815f077c8f84095810201e4016822d047609040b780b5039a079c149809516d21084221907b0f6608a40644095803607a427d80ae810301e401680c501e2020436a8ab702ea067404a8087091a3d640fe8f5e812b026c385809523e63e4c2608e7081ab035441f84a8810346e404040d581aa3daa040c0c501e2026c121802d026604f4398811313a2093c19e80808267021c0168353005a1c2c04d809584a6000c04a8cee810f108c90e808681e3031441b8c05237203c408dc35702e903c6121822d005a20dc062868d2372038486d90e1003606bc0b984fb134e0a4c08d80ae818b01e401680c516d203c455b842120f612ec06440f181c203c41518117050e0722078c02d018a2da403c8421088641ec06483b702810326894826b04ed031641b8ef701c20a8c00d8c05016a07340d791b903ce13ec0578175033a00a40bf8133018902be03c802d045a090c057900501923d7c1b8813a815f10ac205860d002600fc4e1408781362e4a03cc0792102005c2dd85b70b7a038477b81f70396073c4e582e505d21a4434c80a509d610b203cc02d003605e4043804d809a01e408c85c50b9216dc2da85b3001e02bc0784119861a03741678a38815f052c0dc888901d602bc0ef908480f309040b7868c809b17242db800f00f206e40888119037a03743a283cf0b4613bc01e8a87009904662e285c90b6a16cc08c814b85ea075a08cc5c50b9216d42d9888901d6046405741118372172484781cb039e02d41cf816d01ba1d141e785a309de013401e40798b8a17242da85b3047609040b780b5039a1f3c16b8078810f00b441b8087156e05d40888821005230140a5409b813606947384111906e03840438ef70daa05d40ce802d00360a8c05a81e705e60bd4176810709f6327c08886350cd611b40bf8baf0f59044608880df07ee43543494111818a0f3c0c1883b0d25021e070802d0036090c043818f05ce46e40e6811102972da40c04111a37206bc0a5840b022218320a5c4fb029506be88183d516ea1e5c2c88424831f46e411681cf052605ce0b9860d16d2102c088c013011e04420b9c18f08861ecc1148172831f110c3d98229027610ac19d85071c7906062468172810f090c77b80e1106e00b415191b9016a0bcc08381810c1a2da42058013007e023c043418189f646e40a584bb02e709ac0d7414b811e04ee2158a2b1ec5048e17c810701fe1c740ff40f18b8a423c0e581cf03c20aac17288971041020e2c98571010503660018b9a81af109c05ac307039502062118113177e02d203cc449152d01c61788f5a805b00b4265802d161a0ccc00d8071011a01e47a38f591ebe38f41ed804901ae275a03cd0d9005a02340388bf7161a0ccc00d8079010218247d08d3f1cc6030c00990811ba20f241298a9f045d0206016808d0666006c211918710120f9484080c30c7e2c340d283cb09f611a423683450026350203cc02d011a01c4586833300363e6c69c8e71002642046e58251090d01de021824480e301dc2e2802d0c7e01e404080d90246129c0f0831901e20f641ed8071015a36c2091c5c5018603c430482b281e30ccc18c8429210236ba06cc02d011a18fc86c85c50666030c06c86091ac6004c1cc8697210237ca06cc0c30b8a0ccc18c8429210206941228cda810301e403b85c5005a02047b584a7161a0ccc2a480d7a10244a2040d0d9005a023473880790c7e02040788d631796023409d8e70810301dc016808d1ce201e42e2833302ba) (q (ReplayFast.packedGroup 6 0x9cc13f81f50325007600f819900f2026c303809f0136181c03c802100b2007430683431f15027e00a801b1f95026e010801d00b2381c03c809b008a00742718f9480f303bc020c01d06f10086077801d06f2010402c8079003a031401040798082006c00e895500f2023c24e409b8332007400a801b00f1016e0058ea880b31d64020c01d16d100861e88e96803b0104077801d008201640d481e12239007602080592222026c020809f00b60164420801d0042132c18681e90a2a054c11d84a309e6208204fcc050135016626f80ce8083026c030809f00b20a4c15282a909963ca402080898b960382020cf031c660cc460590811e1e2c642588a27024e0114020878b01ea344408482d480b3018459884cb1e5234440e6805b1c66010478185cb04b6022428f836c80830104009800318160164777409f81360334030c01f00c1026e04d801f013e0df2067c0d10861027e04d809f019d034614f887a819f26dc10591b904e5027e04d80cf09be069c0fa84e10396027c83e857f1de5033e04d801f06f9026e04d80ef019b3aa4003800a81970ccc2e79194819310848378415064a039c83540a1803e026e003819880eb38d471880751c71026600f8eb7000e3ea2046c015033102260e7821122060fb41f587d50142061486b882d15fa026c0fd405b95e20aa42388a2114dd01461ea8ca107a5006623c83d48017002c02781f90031013e77a8011961a00440288f1d00b611147948f0f1e6e0574044873307de38cc29c804f1a2102260ae84c701a23c3c2228f29098e34440d883131c65016e781815d09963ca422b80c880233cdc7a0837901123c0c0288f1d0662002c02d895f081e170c31e87331e7a087c79486ed011a38cc5f482ad0e423444008881f04e20a4c04c8da080b70de4787805b08563ca2044c01500a23c741988f0f0016057406585cf081e1ccc79e86ed042e25cc7948d110c7a056c0aa87a71c6606d404480cc819700545878f2e813302640e7408d8532141c23f408388563c9a02dc1f30c7a2f5c87e81ef02aa16cc04185a303750146787800b00a20e7479b805b1e060234794842321ce12c43e6807d1b41023606582e31a21016e79b839d001600541ed805b1e5225847978a311c662eac0e882af0e6604d479e405b9e6e0f6c00a8333011a38cc02484110be6441c1c48f2e80a33c3c7a080510016016c78180cf07363ca2067c051026208ac6d040cb80220e2a02dcf371e8200544b08f2f00b63ca428184b1019e2c1479e881510221d74844810a80b70144199801508461584065400b82ba03bc77a800b02ba03bc02d91771e360574077839d00b503460088d1080b72c340ae80ef1e7e0574077805b1e1e108c87384430f66262415c837f1e79016e0ae80ef0846002c02d8f291e060ccc00a8f1d177e032e8408da080b70574077800b1e1e3c74781801502f9002e0ae80ef1dea2c34005815d01de3c3c79f8f37019604ac794844500b63d0479e850f16d638ca065cf3f1e1e110c3a0843f1e061afc79e812b1e52095c24a84b7025d002e0ae80ef1dea0574077800b06f2132c794400b961a0574077800b1e1e032c7818b3d07da10041ea84fb219e3cfa065c37901da03260018e3280172c340ae80ef02ba0de40d88e331e1e3444008804100162e9479f40c3818635bc01f8ce6818701045e140b9822e149c240403988420c9c83d906f033a41ac01c81e707062fb204dc30903be076c12d83eb07ce030c107809b04f603ac05c89ac8147172405140c38c6a096c1f385c9089e00c411e813e8173005c10c8139084e029205bc2ed139100c644080308147220404d80318062027e0ef80a2806300c40bb409b837a2a02042c085180902462da91b880bb0bbc165405588860c7451f80431ce100b6376860704f210f200fc01b003e3d4400f802d0036027a00fc05d01ae007c5868333005a05e40488f671ebe015484081e101b203c47ac82cd1c79015602e802d01ae007c58680911ece3d7c303843f0ef217247b185c51eba11f4442875d016e461c3768c1f183616d40ae8d1b002601541f1834108da01d4310846903a6177c2f184fb0c9e1b6411983268123007c199802d02f24204061801f0666420402e85c50b6a035c016809b06a602442118319230e34747b6855f1ed5026e00f8333210201742e285c901ae2c34016801b0dfa032c06c80d503b605b40b78119035e425c063849d06ee11b4211833f01720e2469040919b5636c40ac8dae80bb46e406b801f161a00b4068805d1ece03247b1405d81ae03dc02e802d06a5017601680d70036007c1999081106e034404880f70136108c404805d1a56334468e847519d103de00f801b005a035c77b8333210220dc068809101aa2204602831b023605ac24e842306ee349405cc0d7003e004c4888383071203dc05c899281ef139c6d74091961a03141fc8787225209ac0328f711a3a02447b683e31621035e00f8333005a05e484080d70187078400780c301e3045c16a40d98dfa032c34640d7897600b400f83332102035a065cc050482077c0b881cd0052032a06bc40b028a0da206ac0df01a9034641b878701a103562cd81b281a72a0c543812515fd034624a8a4281933d7c18d91b903a2083468d40c5961a051a05cc33305f502d620387ec815f011c0218ce2803f) (ReplayFast.packedGroup 6 0x8c0028073001e01b406e80db048e00ec0a34025822e1d64012818d0202440c1748cba804b1d64290802501fa050c0e7402595060a8c839802703960774075875903c2066407681d10526148427d8c05022e0e7c06e822d02a208fc3ef802907a601bc05980c101360092014c0690fa200f2013ca8305460a4c839852109f603b40e389a10fea08541ec83ed08f603ac06f839f047e28e43ef822d033211b40848025813a2fcc04a4023822e2a9401185270172040404b9102804708ac01484950912123c2498aa5022e0c8c0a981990056074402f806f0292008c0598027004a2a1c0a7822d22361474145818d052618c406b8603013a013c3d982290155017e014848f092600ac034805f07ea16540318be080bf1254244811715060404160851d031607741cf80bb00bd018e03181c71505018e0a1859507e900ae014848f09261fd401583f480770774168402b9342112c3fa402982a608ac0318aa502a608ac03281170fbe215c21b802300de0f6431c826f005200ac2b88b0d099e0d3c0368ad503a20664054803a81571e4c0a68f4c815310dc27d85a1015603fc09f8dc5015237d207fd01d01523eba055cb0d1ba63f7402380fe807710dc27d8b0d1e3a368409f803b01563c520a9c11703c243dc04887f500fe144c377414b8b36164c29689648293045c037821b0fe9051e08b818d150615dc296854b0a9a1f7c011806e80db2684011806c80cb081408b8b4f06060afc03241318262368200ec01d0811051600e8230819300740644083803a020a02ac01d00a902d600e80b480ef007403b4141803a055a09fc01d093504c600e813082070074081413d803a092209dc01d063104e600e83cc826f00742144135803a0b6a099c01d06f504be00e83be825700742a44129803a0af2092c01d0e59048e00e86fa80af007402b411d803a1b2a08cc01d0969044e00e87ca822300745c3410f803a28aa085c01d1439042600e8584820f00741924105803a17d207fc01d13a103e600e876081df007421f40bf803a10ba05bc01d081902c600e842a815b08dc1e940a5803a0a82050c01d0411027600e844280cf0074033408b80763682039c005210101b6002800e80cb041465c80fe800b16dc8dc800480773c3c2038f1c800b0014073832f001600d201cc0eb016207744d0403580a63a82017c01d064d003600e8186800b0014017803901420c142de85bb001a1a445ae859e801b0014006827f05060a0401d9135005e001401c800d05060a0401d803501660cb419785b70b760eb411085fc80730034196832f051e0a4435886af12ed00be19980e7065e1334134806d003a0ccc0738269065e1334002802f00723d94764825306f624047fb8073038603741424039803a0cb419884b11202094c75a8f5507823dca017c01d06660cb419783311fda405c7bf8fbf1db6094c8a88039008e37c2002c01d0666039c1978005099a09a4050802f011601947f68f7f04a600e2032c333065e0cc404e8f65201a3f841298503120601941129098813b0cb419884b11202094c75a8f991eaa3dcc1c38f8e81170ccc00280e704d20cbc266806d803a0ccc197825d120212dc25980f91eb500be19980050142039c134832f099a06640368901011600bc25b84b31eb5022e039801d038a0ccc1978331096e12cc7eb83011b9901ce00e8333065a0cc40398df1202e08d47df4073803a0cb4197833109623e9c6eb82351fc101b6129825d06660cbc1988f7f1eca3e646db83811ee500be199832f09b100160cc8005005e0ccc073800d0b7a0cbc2dd800700da02b484c809d026e098c83b8b5480db0014073806d04c6045c4f8406d800e001401783330b7a0cbc2dd8bdb00da105c19985bd066216ec08e80ff02020b04039854d0a5a10ec2b8869880db0ccc2de832f0b762f6c0038005005e0cc41518122800b00bc036819901420012036c333001a16f419785bb015a2b8404e80ef05ee2d52002c02f00da0cc42dd8005003a041c197833106660b4c196810b01161fc441a87308117094c481406d803a0cc419982d30b760014006832d0b7a0cbc28488eb0216073c83c81cb12060a4c15581dd02f60ba417588cf0d221a640cd84c911421a9c25e8095014a08e48a8402f81ce0194050802f048e01b413a89a080db0ccc2de832f0b7608440e380eb05da0bcc17a80b680cb2cec213402f86620ccc16985bb000a0cb42de832f0332041c0178211038e078c07582ed05ea019434c84c9114218c42b683f5017e244c4a3892f1286252c49086c30c32022a017c3310b76001408381cd0d1a0b0c15f807300da0f64017410786660cb419880450092478c2418daa805f0664198833305a616ec0178004817f0074199832d066245443f8402f86660cb419880bf018e00bc23681090fe2005445d40b7816e1a6408384eb21a9042e0e7907903960b941c2410991e6233c0af88de81ef007444640f5803a4542077c00d01dd03c600e8a3081df0bb4177809c81cf16dc2dd838f01dd038600e842081b3030c02840d7a15e035600e843c81a3007421140cf803a2c3a066c29909fd027e00e84ba813700741da40798342092c5754059803a05a2028c01d063901066d484e71a3500861ff8050803b008400e80ef136e46e2010c021003b0074020402181de06ac4db820b02ea)))) (q (q (ReplayFast.packedGroup 6 0x2c0078043008e34940398db2801f003c001800b008e00041298035096e038401781390eda1c9c91080c8806b00041298453003e000c1d7800b0092088c19980e1020e04643b6822d0526034c84080ae801f114c000801f00060ebc00580490446010c586800f006a00146a240358002094c229801f00060ebc02482230086011c586833301c2041c05b876d045a0a4c069908119a9003e001800b008e2c3419990811b51002e02880098056005400183af0002007c586833308a6420401880d1001220246d3800b080602640028223009a1342005c003027a04ec25b863d1ea90026129810702c200ba001c001003e000c0298021066642046d98009000200d400d802100063e4c7a88015006e029c72240098002006c0108f510042038483d863d0006005402c8f850b9e00d4000806100121464880815502b618f4001817906664204187800b07d201b41e9800f0802436c3268364806f038483d88871686149c20083d906ca015c2528a10806b00047b780030067094c08c80e501ed00c600d800080570004013c01f0331000e58680031eb2000404e8027022a3f82013cb0d00063d64000801f1d7a02743d980e120de28cc3be8fd917763f7a001c001003e2c34001809f1d61000e0018021813e0002001c3332102000400d8b0d1e8e00540628021000638f2011c0051a3500865868da880232d743488a970329003e0008179061e0184043400b8002018400f817904bd000602e805b0016018c000400b80160044781400b8066003a000ce3300023c7401d800f00b6002c7a08021014603cc6d0400b80023c74010803b0016016c00785c900461af41698503004e420403983f91c6624840788036804f3c741c08da0804700ec01080011e3a0cb484080bd1b4100460008022801f00ec79e802106b2000478e805f001e00d400881e1006238cc282807d007d004679e800f00420d6402f80350022000478e80271b4200ac010835900be00d479e800f004e00040458da11e3a044440390bf18522e3c23680451e0500c6000802106b2022c6d08f3d00be00d478e80310a0a00f40888807217e2e3c23680458b96048a018c021001e0d6402f80350022000478e802b8282389c2e58102804f00ac719802100023c74282803f0b9620f477c822d0062009c7a0403f80023c7401ecd11049a3c0a015c0011e3a38cc03f8f030fba3cda013cf3705ba12c423687ef023900460008b4b1e39003e02780011e3a003c021805f002200f40134011801e000478e80430096019c01080011e3a3c0454a80f9080e01c46d0400f80be3cf40078011009e0112008c0011e3a00ac0088bab10e23d02007c0e31e7a00840008f1d009e00f40228065001e07042e282ff00e200fa032c47701a2461c08781890255018e0028d10809f017c010804f0331017e01080011e3a057402f8063007a01f46d084b10279018e02f80150042000478e8e330a0a02d46d0807d1e05017e0008f1d0216008201dc00b1e5100865868f0e80172c340058f0e8023000478e83db053a0784753400f9a1a0014717400b9dea2c34008803500023c740058f0300fa04c2005c0011e3a002c04880d100be3442005c0011e3a01dc0008f1d1a22078479b83db026e0434797400180d2132c02e822b00de08740e8806909960174115830f0f0e00ec0378331001e0794000888102363bdc1bb822d02d6291c01d8069161a018c11581e909f601bc02e84cb1e823cf40058f011c4e0334776400b80ba01a4265803b00422c34031822b03d22d8427d806f00160f641e984010882019406589928017030c6d08f4100ea036400981270016340a037c22b018900861158063161a166c2d1802080db132c43581dd0d1500ee034805d099600ec02d406980d201747944069a46602c419891991e1d01968ea812b1a0e0f8c786403f9b423444009803f0225018e0cb898709262dac28c82c909ee26b4056405f8086020201dc0050075017607387be809f172c0524045800a341201ec005052900de54a8f00800326dc0004003808a0142000c01f181600f401b80011c523c2400f80031ddd00060278037007a007c2e48f3d071203448c3833f08ee020c000803b0abe342a027c037007a007c2e48f3d0b8a3c94717804f00023cd2027c507021d00de00f85c5009e01747968e2f017e1e143ac8ef11b4200dc07d83471e650176605803d003e3c3c2da838901a204dc8738b37067d013e2658c0b007a007c2e285b51e2a3cd479d813707c600ec68b403d8b96302c00f8efb1e02389c2e48f3d0b6a04a40c8803d09963c1477682990db213ec01d83d516ea296c1ff403d8b96302c00f804f1df50006586801f0996172c01e8001009f02c477f4001803e172c2e285c91e7a132c01e804f0002033c0a28f24809f007c2e584cb007a3ca409a8112807b38a47778efb00063c2201dc08503c21a32011c01300463c7201ccb0d1d6100ae23b80568053098c16b805c804f044c74f402589620412011c0430225002e14d82990f11001603980050e42009401180db028e0a8c0448199000a006c0054005804a008c08b80270fbe2a1c00280db08e21a041548427031a2a0c11f85170126128c03785a307e900160138a870fbe00940118117000a01cc0078247028e0a8c014814b094608fc01c40298b22152c4b24027804a) (ReplayFast.packedGroup 4 0x66452f80051c7a398408a800a8027003c010802b1a36004c010801d066203448408040803b0084000801f1d6200840008007017e1cf47ac801d1ecd00ae001802380423d6a00ec5030249003e000809f1e8d00360018f7b001a01f47a8400d80e61d64006800f003a3492007cf59095e005c04e80d10eea1d348738365080201ea006c75900fa3d540398f73003a34a2005c0050016103c8fe400b800a402c73382971c0500260028e3c80070004006802b0266114c00f8003075e002404e846f0446003c0058b0d004602840288043000a350c5dd8d3c804700ac0168001001a00bc0af813308a6007c00183af001202742378223001e002c0038b0d00463d9a006c4530002007c00183af00120274237822301aa42bc007800b0056001c58682531ece00340b281a300473d745dd8f5f1ec61f9c011400d800200b401581d102be2d4c006402d8002002406a90af01de1de4007800b0cde00ac0038b0d00f2058c0b381a3033e00cc12982591ece307c60d8f5d17763d7c7b181d50dda00b4096864f09ba1a8a019c00901aa42bc015816703a2000432980e0801f003c005863d001200040158003075e007c1998453013a04ec2378223006604bc002908119a100ce0008003001618f409d800f00360ccc8408da6801f00cc000400b8006)) (q (ReplayFast.packedGroup 3 0x420468e85bb0b7a297c7b580550962241c5b7845d07063dc427d80e9001d004e58680090022005408540118002007c0298038800b000c06a90af0002001c00280110026031c23688bf02120f6400c40138002001c11682070f26074434640118006001408f81210d1a01ac00c400b8002002c077400f80521a9c008400b896200941298bd08013000400d80030046004c0078001001203440138015001600745e2882f0092372a00ec0051cc9002e03980128013004c03980d1001e000400f808d002600745e280090002007c0cc809d001e0cc40468013003a03445e28061042e002c07a401d811e36a2005c001003e) (q (ReplayFast.packedGroup 1 0x2c3400480010eb2001406880b1000636b42738d1e8003000c7bd8b0d001207b40008b0d0022001c00980d121a2439c04e8009002a05e40398017001a) (ReplayFast.packedGroup 0 0x600c40008fbb161a002400580311ea200060108011002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34137 : (runProg 6 (evenMask 217) (s34137,get4 s34137 0) p34137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s34137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7790 u118 118),(R u1 Z4 1)⟩,⟨(R u32 Z1209 32),Z5185,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z6424,Z1977,Z1977⟩,⟨Z2678,(R Z7166 u118 118),Z2678,Z2678⟩⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,⟨(R u96 Z1444 96),Z5407,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2159 u10 10),Z6619,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3032,(R Z7474 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4492,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z5746,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2308,(R (R Z6955 u55 55) u119 119),Z2308,Z2308⟩,⟨Z3191,(R Z7592 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4841,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1817,Z6116,Z1817,Z1817⟩,⟨(R u112 Z2436 112),Z7080,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,(R Z7717 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,Z7806,(R u65 Z130 65)⟩,⟨(R u96 Z1247 96),Z5249,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2026 u119 119),(R Z6501 u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2755 u50 50),Z7408,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z349 u69 69),Z3885,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1502,Z5563,Z1502,Z1502⟩,⟨(R u74 Z2182 74),Z6664,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3075,Z7492,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z715 74),Z4604,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1658 96),Z5825,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2336,(R Z6986 u89 89),Z2336,Z2336⟩,⟨(R Z3261 u119 119),Z7610,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z991,Z4909,Z991,Z991⟩,⟨(R u68 Z1857 68),(R Z6149 u118 118),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2480 112),(R (R Z7103 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3495,(R Z7736 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3773,(R Z7824 u118 118),(R u1 Z199 1)⟩,⟨(R u74 Z1350 74),Z5277,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2061 112),Z6534,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2942 u89 89),(R Z7438 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4235,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),Z5671,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2227,(R (R Z6700 u55 55) u119 119),Z2227,Z2227⟩,⟨Z3108,Z7533,Z3108,Z3108⟩⟩,⟨⟨Z774,Z4695,Z774,Z774⟩,⟨(R Z1735 u50 50),Z5865,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2360 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,(R (R Z7629 u55 55) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u68 Z1031 68),Z5056,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1887,Z6318,Z1887,Z1887⟩,⟨(R u113 Z2550 113),Z7131,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3555,Z7753,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z270,Z3830,(R Z7848 u118 118),Z270⟩,⟨Z1404,Z5332,Z1404,Z1404⟩,⟨Z2121,Z6576,Z2121,Z2121⟩,⟨Z2990,Z7455,Z2990,Z2990⟩⟩,⟨⟨(R u74 Z607 74),Z4355,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1581 32),Z5702,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z6898,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),(R (R Z7553 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z897,Z4745,Z897,Z897⟩,⟨(R (R Z1788 u3 3) u51 51),Z6066,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2403 48),(R (R Z7023 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1127 85),Z5127,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1941,Z6362,Z1941,Z1941⟩,⟨Z2646,(R (R Z7148 u55 55) u119 119),Z2646,Z2646⟩,⟨Z3632,Z7774,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3668,Z7794,(R u1 Z14 1)⟩,⟨(R u32 Z1216 32),Z5197,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1995,(R (R Z6434 u55 55) u119 119),Z1995,Z1995⟩,⟨(R u49 Z2687 49),Z7170,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z316,Z3872,Z316,Z316⟩,⟨(R u96 Z1451 96),Z5459,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2166 74),Z6632,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3042,Z7478,Z3042,Z3042⟩⟩,⟨⟨Z671,Z4507,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5775,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2315,Z6963,Z2315,Z2315⟩,⟨(R Z3208 u118 118),Z7598,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z969,Z4853,Z969,Z969⟩,⟨Z1821,Z6129,Z1821,Z1821⟩,⟨(R u48 Z2462 48),Z7087,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3447,(R Z7722 u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3756,(R Z7810 u118 118),(R u68 Z175 68)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5257,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2030,(R Z6510 u89 89),Z2030,Z2030⟩,⟨Z2852,Z7414,Z2852,Z2852⟩⟩,⟨⟨Z377,Z3938,Z377,Z377⟩,⟨(R u85 Z1512 85),Z5586,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2197,(R (R (R Z6674 u55 55) u118 118) u119 119),Z2197,Z2197⟩,⟨Z3081,(R (R Z7497 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R u11 Z736 11),Z4619,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5836,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2340,(R Z6990 u89 89),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7614 u55 55) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1017,Z4926,Z1017,Z1017⟩,⟨(R u68 Z1863 68),(R (R Z6155 u55 55) u119 119),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2484 112),(R Z7119 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3501,Z7740,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3797,(R (R Z7828 u55 55) u119 119),(R u1 Z212 1)⟩,⟨(R u11 Z1363 11),Z5288,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u112 Z2070 112),Z6542,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R Z7442 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u11 Z518 11),Z4255,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1557 96),Z5682,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2237 u75 75),Z6712,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3115,Z7537,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4707,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1750,Z5872,Z1750,Z1750⟩,⟨(R u48 Z2364 48),Z7009,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R Z7689 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5062,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1894,(R Z6330 u118 118),Z1894,Z1894⟩,⟨(R u113 Z2557 113),Z7135,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3561,Z7757,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z289,Z3847,Z289,Z289⟩,⟨(R (R Z1410 u75 75) u89 89),Z5359,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2134 u73 73),(R (R Z6586 u55 55) u119 119),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2996,Z7459,Z2996,Z2996⟩⟩,⟨⟨Z622,Z4367,Z622,Z622⟩,⟨(R u96 Z1601 96),Z5707,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),(R Z6935 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),(R (R Z7562 u55 55) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z908 u50 50),Z4763,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1797,Z6078,Z1797,Z1797⟩,⟨(R u48 Z2408 48),(R (R Z7032 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z7705 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1154,Z5141,Z1154,Z1154⟩,⟨Z1954,(R Z6384 u118 118),Z1954,Z1954⟩,⟨(R (R Z2650 u50 50) u51 51),Z7152,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3639,(R (R Z7778 u55 55) u119 119),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3697,(R Z7798 u118 118),(R u1 Z41 1)⟩,⟨(R u96 Z1229 96),Z5216,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,Z6442,Z2004,Z2004⟩,⟨Z2738,(R Z7400 u89 89),Z2738,Z2738⟩⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨(R u96 Z1458 96),Z5505,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2170,(R (R Z6640 u55 55) u119 119),Z2170,Z2170⟩,⟨Z3047,(R Z7482 u118 118),Z3047,Z3047⟩⟩,⟨⟨(R Z694 u10 10),Z4535,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1650 96),Z5794,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2327,(R (R Z6967 u55 55) u119 119),Z2327,Z2327⟩,⟨(R Z3233 u55 55),Z7602,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z981,Z4877,Z981,Z981⟩,⟨(R Z1844 u4 4),Z6134,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2472 112),Z7092,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3454,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3761,(R (R Z7814 u55 55) u119 119),(R u68 Z186 68)⟩,⟨Z1322,Z5262,Z1322,Z1322⟩,⟨(R u48 Z2039 48),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7418 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u68 Z391 68),Z4047,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1522 32),Z5623,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u11 Z2204 11),(R Z6680 u118 118),(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3088,(R Z7513 u89 89),Z3088,Z3088⟩⟩,⟨⟨(R u11 Z742 11),Z4635,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5854,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2344,Z6995,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7620,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1022,Z4993,Z1022,Z1022⟩,⟨Z1873,Z6162,Z1873,Z1873⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7123 u89 89) u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3509,Z7745,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z256,Z3813,(R Z7834 u118 118),Z256⟩,⟨(R u11 Z1372 11),Z5298,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u112 Z2076 112),(R Z6552 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7447,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4299,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1561 96),Z5687,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2241 u75 75),(R Z6890 u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3125,(R Z7541 u118 118),Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4717,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1760 u66 66),Z6030,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2378 112),Z7014,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z1095,Z5068,Z1095,Z1095⟩,⟨(R Z1919 u69 69),Z6340,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2604 113),(R Z7140 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,(R (R Z7763 u55 55) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3855,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2139,Z6594,Z2139,Z2139⟩,⟨Z3005,(R (R Z7464 u55 55) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z634,Z4423,Z634,Z634⟩,⟨(R u96 Z1605 96),Z5727,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z6939,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,(R Z7582 u89 89),Z3166,Z3166⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4773,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1801,(R (R Z6086 u55 55) u119 119),Z1801,Z1801⟩,⟨(R u112 Z2428 112),(R Z7071 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3427,(R Z7709 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u85 Z1177 85),Z5145,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1963,(R Z6406 u89 89),Z1963,Z1963⟩,⟨Z2664,Z7156,Z2664,Z2664⟩,⟨Z3645,(R Z7782 u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3704,Z7802,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,(R Z6494 u89 89),Z2016,Z2016⟩,⟨Z2748,Z7404,Z2748,Z2748⟩⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨Z1485,Z5543,Z1485,Z1485⟩,⟨(R u74 Z2177 74),Z6648,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3051,Z7486,Z3051,Z3051⟩⟩,⟨⟨(R u74 Z703 74),Z4575,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1654 96),Z5813,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,(R Z6982 u89 89),Z2332,Z2332⟩,⟨Z3249,Z7606,Z3249,Z3249⟩⟩,⟨⟨(R Z986 u81 81),Z4889,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u68 Z1848 68),Z6140,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2476 112),Z7098,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3488,(R Z7732 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3765,(R Z7818 u118 118),(R u68 (R Z190 u66 66) 68)⟩,⟨(R Z1333 u10 10),Z5266,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2047 48),(R Z6526 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),Z7422,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z498 74),Z4172,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),Z5658,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,(R Z6688 u118 118),Z2217,Z2217⟩,⟨Z3103,Z7523,Z3103,Z3103⟩⟩,⟨⟨Z770,Z4667,Z770,Z770⟩,⟨Z1725,Z5859,Z1725,Z1725⟩,⟨(R u48 Z2349 48),Z7001,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,(R Z7624 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z1027 68),Z5028,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1880,(R Z6306 u89 89),Z1880,Z1880⟩,⟨(R u113 Z2512 113),(R Z7127 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3515,(R Z7749 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z262,Z3826,(R (R (R Z7843 u55 55) u118 118) u119 119),Z262⟩,⟨(R u11 Z1377 11),Z5305,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6566,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2985,Z7451,Z2985,Z2985⟩⟩,⟨⟨Z565,Z4331,Z565,Z565⟩,⟨(R u32 Z1576 32),Z5694,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),Z6894,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3131 u57 57),(R (R Z7548 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4731,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R u112 Z2388 112),Z7019,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,(R Z7697 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z1119 u21 21),Z5072,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1924,Z6347,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z7144,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3617,Z7770,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z302,Z3861,Z302,Z302⟩,⟨(R u32 Z1430 32),Z5393,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2150,(R Z6610 u118 118),Z2150,Z2150⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7470 u55 55) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4475,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1624,Z5742,Z1624,Z1624⟩,⟨(R u112 Z2287 112),Z6944,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R Z7587 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z936,Z4779,Z936,Z936⟩,⟨Z1812,Z6094,Z1812,Z1812⟩,⟨(R u112 Z2432 112),Z7076,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,(R (R Z7713 u89 89) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z1191,Z5173,Z1191,Z1191⟩,⟨(R Z1973 u118 118),Z6414,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2674,Z7162,Z2674,Z2674⟩,⟨Z3653,Z7786,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R (R Z7791 u55 55) u119 119),(R u1 Z6 1)⟩,⟨(R u32 Z1210 32),Z5186,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1984,Z6426,Z1984,Z1984⟩,⟨Z2679,(R (R Z7167 u55 55) u119 119),Z2679,Z2679⟩⟩,⟨⟨Z310,Z3868,Z310,Z310⟩,⟨(R u96 Z1445 96),Z5414,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2162 u10 10),Z6620,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3035,(R (R Z7475 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z668 u69 69),Z4496,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1643 96),Z5749,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2312,(R Z6960 u89 89),Z2312,Z2312⟩,⟨(R Z3205 u118 118),(R (R Z7593 u55 55) u119 119),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4842,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨(R u112 Z2437 112),Z7081,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3443,(R (R Z7718 u89 89) u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3733,Z7807,(R u68 Z172 68)⟩,⟨Z1255,Z5250,Z1255,Z1255⟩,⟨(R Z2027 u119 119),(R Z6502 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2757 u50 50),Z7409,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z350 u69 69),Z3886,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1506 85),Z5565,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2183,Z6668,Z2183,Z2183⟩,⟨Z3077,Z7493,Z3077,Z3077⟩⟩,⟨⟨Z721,Z4607,Z721,Z721⟩,⟨Z1659,Z5826,Z1659,Z1659⟩,⟨Z2337,(R (R Z6987 u89 89) u118 118),Z2337,Z2337⟩,⟨(R Z3262 u119 119),Z7611,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z993,Z4910,Z993,Z993⟩,⟨Z1858,(R Z6150 u118 118),Z1858,Z1858⟩,⟨(R u112 Z2481 112),Z7104,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3496,(R (R Z7737 u55 55) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R Z7825 u118 118),(R u1 Z201 1)⟩,⟨(R u74 Z1353 74),Z5279,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2064 112),Z6537,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R (R Z7439 u89 89) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4236,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z5674,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2229,Z6704,Z2229,Z2229⟩,⟨Z3109,(R Z7534 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R Z775 u75 75),Z4696,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1736 u50 50),Z5868,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2361 48),Z7006,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,Z7631,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z1035 68),Z5058,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1891,Z6322,Z1891,Z1891⟩,⟨(R u113 Z2551 113),(R Z7132 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3557,(R Z7754 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z272,Z3831,(R (R Z7850 u55 55) u119 119),Z272⟩,⟨(R (R Z1407 u75 75) u89 89),Z5334,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2130,Z6580,Z2130,Z2130⟩,⟨Z2993,(R Z7456 u118 118),Z2993,Z2993⟩⟩,⟨⟨Z618,Z4359,Z618,Z618⟩,⟨(R u32 Z1582 32),Z5704,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2260 48),Z6899,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),(R (R (R Z7557 u55 55) u118 118) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z905 u50 50),Z4751,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6070,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2404 48),(R (R (R Z7027 u55 55) u118 118) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,(R Z7702 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u85 Z1129 85),Z5132,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1943,Z6366,Z1943,Z1943⟩,⟨Z2647,Z7149,Z2647,Z2647⟩,⟨Z3633,Z7775,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3670,Z7795,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1218 32),Z5203,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1998 u55 55),(R (R Z6436 u55 55) u119 119),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u49 Z2698 49),Z7171,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z320,Z3873,Z320,Z320⟩,⟨(R u96 Z1452 96),Z5480,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2167,(R Z6634 u118 118),Z2167,Z2167⟩,⟨Z3043,(R (R (R Z7479 u55 55) u118 118) u119 119),Z3043,Z3043⟩⟩,⟨⟨Z679,Z4511,Z679,Z679⟩,⟨(R u96 Z1647 96),Z5776,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2317,Z6964,Z2317,Z2317⟩,⟨(R Z3210 u118 118),Z7599,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z972,Z4854,Z972,Z972⟩,⟨Z1839,Z6130,Z1839,Z1839⟩,⟨(R u48 Z2466 48),Z7088,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3449,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3758,(R Z7811 u118 118),(R u68 Z176 68)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5258,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),(R Z6512 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2865 u55 55),Z7415,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z379 u4 4),Z4035,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1515 u89 89),Z5597,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u11 Z2198 11),(R (R (R Z6675 u55 55) u118 118) u119 119),(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3082,Z7498,Z3082,Z3082⟩⟩,⟨⟨(R u11 Z737 11),Z4620,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5837,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2341,(R Z6991 u89 89),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7617,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u68 Z1018 68),Z4929,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1864 68),(R (R Z6156 u55 55) u119 119),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2485 112),(R Z7120 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,Z7741,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z247,Z3800,(R (R Z7829 u55 55) u119 119),Z247⟩,⟨(R u11 Z1368 11),Z5289,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u112 Z2071 112),Z6546,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R Z7443 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u11 Z519 11),Z4267,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1558 96),Z5684,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2238 u75 75),Z6886,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3119,Z7538,Z3119,Z3119⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4708,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1752,Z5930,Z1752,Z1752⟩,⟨(R u112 Z2375 112),Z7010,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3327,(R Z7690 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5064,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1896,(R (R Z6334 u55 55) u119 119),Z1896,Z1896⟩,⟨(R u113 Z2558 113),Z7137,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3564,(R (R (R Z7759 u55 55) u118 118) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z293,Z3848,Z293,Z293⟩,⟨(R Z1411 u75 75),Z5360,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2135 u73 73),(R (R Z6588 u55 55) u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2997,Z7460,Z2997,Z2997⟩⟩,⟨⟨Z628,Z4404,Z628,Z628⟩,⟨(R u96 Z1602 96),Z5712,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2274 112),Z6936,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R (R Z7563 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z920,Z4768,Z920,Z920⟩,⟨Z1798,Z6080,Z1798,Z1798⟩,⟨(R u48 Z2409 48),(R (R Z7033 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R Z7706 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1165,Z5142,Z1165,Z1165⟩,⟨Z1955,(R (R Z6386 u55 55) u119 119),Z1955,Z1955⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7153 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3641,Z7779,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3699,(R (R Z7799 u55 55) u119 119),(R u1 Z42 1)⟩,⟨(R u96 Z1232 96),Z5217,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,Z6444,Z2007,Z2007⟩,⟨Z2742,Z7401,Z2742,Z2742⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨Z1466,Z5508,Z1466,Z1466⟩,⟨(R u74 Z2171 74),Z6642,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3048,(R (R Z7483 u55 55) u119 119),Z3048,Z3048⟩⟩,⟨⟨Z695,Z4536,Z695,Z695⟩,⟨(R u96 Z1651 96),Z5801,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2328,Z6968,Z2328,Z2328⟩,⟨Z3234,Z7603,Z3234,Z3234⟩⟩,⟨⟨(R Z983 u81 81),Z4879,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,Z6137,Z1845,Z1845⟩,⟨(R u112 Z2473 112),Z7094,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3455,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3762,Z7815,(R u68 Z187 68)⟩,⟨(R Z1328 u10 10),Z5263,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2041 48),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2892 u118 118),(R (R Z7419 u55 55) u119 119),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u68 Z392 68),Z4079,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1523 32),Z5624,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u11 Z2205 11),(R Z6682 u118 118),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3094,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3094,Z3094⟩⟩,⟨⟨(R u11 Z743 11),Z4643,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5855,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2345,(R (R Z6997 u55 55) u119 119),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7621,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u68 Z1023 68),Z4994,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1874,Z6166,Z1874,Z1874⟩,⟨(R u113 Z2506 113),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,Z7746,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z258,Z3816,(R Z7835 u118 118),Z258⟩,⟨(R u11 Z1374 11),Z5299,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨Z2083,(R (R Z6554 u55 55) u119 119),Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7448 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4303,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1573 32),Z5690,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),Z6891,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3126 u57 57),(R (R Z7542 u55 55) u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4719,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1761 u66 66),Z6032,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2385 112),Z7016,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,(R Z7694 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1111,Z5069,Z1111,Z1111⟩,⟨(R (R Z1920 u69 69) u117 117),Z6342,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2605 113),(R (R Z7141 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,(R (R Z7764 u55 55) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3856,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1424 32),Z5376,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,Z6596,Z2141,Z2141⟩,⟨Z3006,Z7465,Z3006,Z3006⟩⟩,⟨⟨Z638,Z4452,Z638,Z638⟩,⟨(R u96 Z1606 96),Z5733,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z6940,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,(R (R Z7583 u89 89) u118 118),Z3167,Z3167⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4775,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1808,(R (R Z6088 u55 55) u119 119),Z1808,Z1808⟩,⟨(R u112 Z2429 112),Z7072,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3428,(R Z7710 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u85 Z1185 85),Z5146,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1968,(R Z6408 u89 89),Z1968,Z1968⟩,⟨Z2671,(R Z7158 u118 118),Z2671,Z2671⟩,⟨Z3647,(R (R Z7783 u55 55) u119 119),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3706,(R Z7803 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,(R Z6497 u89 89),Z2018,Z2018⟩,⟨Z2749,Z7405,Z2749,Z2749⟩⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨(R Z1488 u21 21),Z5545,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u74 Z2178 74),Z6650,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3052,Z7487,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z704 74),Z4579,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1655 96),Z5815,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,(R Z6983 u89 89),Z2333,Z2333⟩,⟨Z3250,(R Z7607 u118 118),Z3250,Z3250⟩⟩,⟨⟨(R Z988 u81 81),Z4900,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u68 Z1853 68),Z6142,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2477 112),Z7099,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3489,Z7733,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3767,(R (R Z7819 u55 55) u119 119),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u74 Z1347 74),Z5267,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2048 48),(R Z6528 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2930 113),(R Z7434 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4181,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),Z5666,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2218,(R (R Z6692 u55 55) u119 119),Z2218,Z2218⟩,⟨Z3104,(R (R Z7527 u55 55) u119 119),Z3104,Z3104⟩⟩,⟨⟨(R Z771 u75 75),Z4671,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1727,Z5860,Z1727,Z1727⟩,⟨(R u48 Z2351 48),Z7002,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,(R Z7626 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z1028,Z5030,Z1028,Z1028⟩,⟨Z1881,(R Z6308 u89 89),Z1881,Z1881⟩,⟨(R u113 Z2513 113),Z7128,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3530,(R (R Z7750 u55 55) u119 119),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z263,Z3827,(R (R (R Z7844 u55 55) u118 118) u119 119),Z263⟩,⟨(R u11 Z1379 11),Z5306,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6570,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2986,Z7452,Z2986,Z2986⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4335,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1578 32),Z5695,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z6895,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3141,Z7550,Z3141,Z3141⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨(R u112 Z2389 112),Z7020,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3372,(R Z7698 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u85 Z1122 85),Z5083,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1930,Z6351,Z1930,Z1930⟩,⟨(R Z2626 u119 119),Z7145,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3618,(R Z7771 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z303,Z3862,Z303,Z303⟩,⟨(R u32 Z1431 32),Z5394,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2153,(R Z6612 u118 118),Z2153,Z2153⟩,⟨(R (R Z3023 u51 51) u57 57),Z7471,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4480,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1627 32),Z5743,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,Z6945,Z2295,Z2295⟩,⟨Z3182,Z7588,Z3182,Z3182⟩⟩,⟨⟨Z941,Z4793,Z941,Z941⟩,⟨Z1813,Z6098,Z1813,Z1813⟩,⟨(R u112 Z2433 112),(R Z7077 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R Z1199 u119 119),Z5178,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1974 u118 118),Z6416,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2675,(R (R (R Z7163 u55 55) u118 118) u119 119),Z2675,Z2675⟩,⟨Z3656,(R (R (R Z7787 u55 55) u118 118) u119 119),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R (R Z7792 u55 55) u119 119),(R u1 Z7 1)⟩,⟨(R u32 Z1212 32),Z5189,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1988,Z6428,Z1988,Z1988⟩,⟨Z2680,(R (R Z7168 u55 55) u119 119),Z2680,Z2680⟩⟩,⟨⟨Z314,Z3869,Z314,Z314⟩,⟨(R u96 Z1446 96),Z5417,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2164,Z6622,Z2164,Z2164⟩,⟨Z3037,Z7476,Z3037,Z3037⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4499,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z5752,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2313,Z6961,Z2313,Z2313⟩,⟨(R Z3206 u118 118),Z7596,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z967,Z4843,Z967,Z967⟩,⟨Z1819,(R Z6126 u89 89),Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z7082,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3735,(R (R (R Z7808 u55 55) u118 118) u119 119),(R u68 Z173 68)⟩,⟨(R Z1275 u9 9),Z5252,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2028 u119 119),(R Z6503 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2759 u50 50),Z7410,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z352 u69 69),Z3894,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1507 85),Z5573,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2189,Z6670,Z2189,Z2189⟩,⟨Z3078,Z7495,Z3078,Z3078⟩⟩,⟨⟨Z724,Z4615,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5827,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2338,(R (R (R Z6988 u55 55) u89 89) u119 119),Z2338,Z2338⟩,⟨Z3264,Z7612,Z3264,Z3264⟩⟩,⟨⟨(R Z1014 u4 4),Z4915,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1859 68),(R (R Z6153 u55 55) u119 119),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2482 112),Z7105,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3498,Z7738,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3793,(R Z7826 u118 118),(R u1 Z205 1)⟩,⟨(R Z1355 u89 89),Z5284,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2065 112),Z6538,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R (R (R Z7440 u55 55) u89 89) u119 119),Z2958,Z2958⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4243,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1549 96),Z5679,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2232,Z6706,Z2232,Z2232⟩,⟨Z3113,(R (R Z7535 u55 55) u119 119),Z3113,Z3113⟩⟩,⟨⟨Z777,Z4703,Z777,Z777⟩,⟨(R Z1737 u50 50),Z5870,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2362 48),Z7007,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3324,Z7632,Z3324,Z3324⟩⟩,⟨⟨Z1037,Z5060,Z1037,Z1037⟩,⟨Z1892,Z6324,Z1892,Z1892⟩,⟨(R u113 Z2552 113),(R (R Z7133 u55 55) u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3559,(R (R Z7755 u55 55) u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z287,Z3832,Z287,Z287⟩,⟨(R Z1408 u89 89),Z5353,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2131 u73 73),(R Z6582 u118 118),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2994,(R (R Z7457 u55 55) u119 119),Z2994,Z2994⟩⟩,⟨⟨Z620,Z4361,Z620,Z620⟩,⟨(R u96 Z1599 96),Z5705,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2261 48),Z6900,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),(R Z7558 u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z906 u50 50),Z4756,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6074,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2405 48),(R Z7028 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,(R Z7703 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R Z1147 u118 118),Z5133,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1950,Z6370,Z1950,Z1950⟩,⟨Z2648,Z7150,Z2648,Z2648⟩,⟨Z3635,Z7776,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7796,(R u65 Z27 65)⟩,⟨(R u32 Z1219 32),Z5211,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1999,Z6438,Z1999,Z1999⟩,⟨Z2736,Z7172,Z2736,Z2736⟩⟩,⟨⟨(R Z322 u3 3),Z3874,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1456 96),Z5496,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2168,(R Z6636 u118 118),Z2168,Z2168⟩,⟨Z3045,(R Z7480 u118 118),Z3045,Z3045⟩⟩,⟨⟨Z680,Z4512,Z680,Z680⟩,⟨(R u96 Z1648 96),Z5785,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2319,Z6965,Z2319,Z2319⟩,⟨Z3211,(R Z7600 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z979,Z4860,Z979,Z979⟩,⟨(R Z1841 u4 4),Z6131,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u48 Z2467 48),(R Z7090 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3451,(R (R Z7724 u89 89) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3759,(R (R Z7812 u55 55) u119 119),(R u68 Z177 68)⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨(R u48 Z2035 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,Z7416,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z380 68),Z4041,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1520 32),Z5603,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2200,(R (R (R Z6676 u55 55) u118 118) u119 119),Z2200,Z2200⟩,⟨Z3086,Z7499,Z3086,Z3086⟩⟩,⟨⟨Z739,Z4625,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5849,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2342,Z6992,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7618 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1019,Z4931,Z1019,Z1019⟩,⟨Z1865,Z6158,Z1865,Z1865⟩,⟨(R u112 Z2487 112),(R Z7121 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,Z7742,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z249,Z3810,Z7830,Z249⟩,⟨Z1369,Z5291,Z1369,Z1369⟩,⟨(R u112 Z2073 112),Z6548,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7444,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u11 Z522 11),Z4275,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1559 96),Z5685,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2239 u75 75),Z6887,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3120,Z7539,Z3120,Z3120⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4711,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1755,(R (R Z5938 u55 55) u119 119),Z1755,Z1755⟩,⟨(R u112 Z2376 112),(R Z7011 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,(R Z7691 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5066,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1897,(R (R Z6336 u55 55) u119 119),Z1897,Z1897⟩,⟨(R Z2574 u118 118),Z7138,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3566,(R Z7760 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3852,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5362,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2136,Z6590,Z2136,Z2136⟩,⟨Z2998,Z7462,Z2998,Z2998⟩⟩,⟨⟨Z632,Z4407,Z632,Z632⟩,⟨(R u96 Z1603 96),Z5724,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),Z6937,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,(R Z7578 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z922,Z4769,Z922,Z922⟩,⟨Z1799,(R Z6082 u118 118),Z1799,Z1799⟩,⟨(R u48 Z2410 48),Z7068,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3424,(R (R Z7707 u89 89) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5143,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1957,(R (R Z6388 u55 55) u119 119),Z1957,Z1957⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7154 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3642,Z7780,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3701,Z7800,(R u1 Z45 1)⟩,⟨(R u96 Z1235 96),Z5226,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z6446,Z2010,Z2010⟩,⟨Z2743,Z7402,Z2743,Z2743⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨Z1472,Z5524,Z1472,Z1472⟩,⟨(R u74 Z2172 74),Z6644,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3049,(R (R Z7484 u55 55) u119 119),Z3049,Z3049⟩⟩,⟨⟨(R Z697 u10 10),Z4539,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),Z5806,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2329,Z6969,Z2329,Z2329⟩,⟨(R Z3235 u55 55),Z7604,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z984 u81 81),Z4880,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z6138,Z1846,Z1846⟩,⟨(R u112 Z2474 112),(R Z7096 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3456,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3763,Z7816,(R u68 (R Z188 u66 66) 68)⟩,⟨Z1329,Z5264,Z1329,Z1329⟩,⟨(R u48 Z2044 48),(R Z6523 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2921 113),Z7420,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,⟨(R u32 Z1530 32),Z5649,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u11 Z2207 11),(R Z6684 u118 118),(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3099,(R Z7520 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z748,Z4647,Z748,Z748⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨Z2346,Z6998,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7622,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1024,Z5001,Z1024,Z1024⟩,⟨Z1875,Z6294,Z1875,Z1875⟩,⟨(R u113 Z2508 113),(R Z7125 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3512,Z7747,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z260,Z3817,(R Z7836 u118 118),Z260⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨Z2084,(R (R Z6556 u55 55) u119 119),Z2084,Z2084⟩,⟨Z2978,(R (R Z7449 u55 55) u119 119),Z2978,Z2978⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4307,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1574 32),Z5692,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2247 48),Z6892,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3128 u57 57),Z7545,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4720,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1762 u66 66),Z6042,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2386 112),(R Z7017 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z7695 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1113,Z5070,Z1113,Z1113⟩,⟨(R (R Z1922 u69 69) u117 117),Z6345,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u113 Z2615 113),Z7142,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3615,(R (R Z7765 u55 55) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3859,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1425 32),Z5381,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2142,Z6598,Z2142,Z2142⟩,⟨Z3009,Z7468,Z3009,Z3009⟩⟩,⟨⟨(R Z639 u9 9),Z4459,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1607 96),Z5738,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),(R (R Z6942 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4776,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1809,Z6090,Z1809,Z1809⟩,⟨(R u112 Z2430 112),Z7073,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3430,(R Z7711 u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u85 Z1186 85),Z5147,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1971 u118 118),Z6410,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2672,(R (R Z7159 u55 55) u119 119),Z2672,Z2672⟩,⟨Z3649,Z7784,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3708,(R (R Z7804 u55 55) u119 119),(R u65 Z126 65)⟩,⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2024 u119 119),(R Z6498 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2750,(R Z7406 u118 118),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u69 69),Z3882,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1500 85),Z5560,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2179,(R Z6656 u118 118),Z2179,Z2179⟩,⟨Z3054,Z7488,Z3054,Z3054⟩⟩,⟨⟨Z705,Z4583,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5816,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2334,(R Z6984 u89 89),Z2334,Z2334⟩,⟨Z3256,(R (R Z7608 u55 55) u119 119),Z3256,Z3256⟩⟩,⟨⟨Z989,Z4903,Z989,Z989⟩,⟨(R u68 Z1854 68),Z6146,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2478 112),Z7100,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3491,Z7734,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3769,Z7822,(R u68 (R Z193 u66 66) 68)⟩,⟨Z1348,Z5269,Z1348,Z1348⟩,⟨(R u48 Z2050 48),(R Z6530 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2933 113),(R Z7435 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z504 74),Z4211,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),Z5668,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2223,(R (R Z6696 u55 55) u119 119),Z2223,Z2223⟩,⟨Z3105,Z7531,Z3105,Z3105⟩⟩,⟨⟨(R Z772 u75 75),Z4676,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1730,Z5861,Z1730,Z1730⟩,⟨(R u48 Z2352 48),Z7003,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R (R Z7627 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u68 Z1029 68),Z5043,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1885,Z6310,Z1885,Z1885⟩,⟨(R u113 Z2518 113),Z7129,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,Z7751,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z265,Z3828,(R (R (R Z7845 u55 55) u118 118) u119 119),Z265⟩,⟨(R u11 Z1380 11),Z5309,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6572,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,Z7453,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4339,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u32 Z1579 32),Z5696,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),(R Z6896 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,Z7551,Z3147,Z3147⟩⟩,⟨⟨Z883,Z4733,Z883,Z883⟩,⟨(R Z1786 u51 51),(R Z6058 u89 89),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2390 112),Z7021,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3375,(R Z7699 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u85 Z1124 85),Z5097,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1931,(R Z6358 u89 89),Z1931,Z1931⟩,⟨Z2628,Z7146,Z2628,Z2628⟩,⟨Z3619,(R (R Z7772 u55 55) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z304,Z3863,Z304,Z304⟩,⟨(R u32 Z1432 32),Z5404,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2157,(R (R Z6614 u55 55) u119 119),Z2157,Z2157⟩,⟨(R (R Z3025 u51 51) u57 57),Z7472,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4487,Z660,Z660⟩,⟨(R u32 Z1628 32),Z5744,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2302,Z6946,Z2302,Z2302⟩,⟨Z3184,Z7589,Z3184,Z3184⟩⟩,⟨⟨(R Z958 u51 51),Z4820,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1814,Z6110,Z1814,Z1814⟩,⟨(R u112 Z2434 112),(R (R Z7078 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,(R Z7715 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u32 Z1203 32),Z5183,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1975 u118 118),Z6418,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2676,(R Z7164 u118 118),Z2676,Z2676⟩,⟨Z3658,(R Z7788 u118 118),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3666,(R (R Z7793 u55 55) u119 119),(R u1 Z13 1)⟩,⟨(R u32 Z1215 32),Z5192,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,(R Z6432 u118 118),Z1990,Z1990⟩,⟨(R u49 Z2686 49),(R (R Z7169 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z315,Z3870,Z315,Z315⟩,⟨(R u96 Z1450 96),Z5453,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2165,Z6624,Z2165,Z2165⟩,⟨Z3041,Z7477,Z3041,Z3041⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4503,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z5760,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2314,Z6962,Z2314,Z2314⟩,⟨Z3207,Z7597,Z3207,Z3207⟩⟩,⟨⟨Z968,Z4848,Z968,Z968⟩,⟨Z1820,(R Z6128 u89 89),Z1820,Z1820⟩,⟨(R u48 Z2461 48),Z7086,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3446,(R Z7720 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3737,(R Z7809 u118 118),(R u68 Z174 68)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5253,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2029 u119 119),(R Z6506 u89 89),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2840,Z7413,Z2840,Z2840⟩⟩,⟨⟨Z353,Z3902,Z353,Z353⟩,⟨Z1508,Z5574,Z1508,Z1508⟩,⟨Z2191,Z6672,Z2191,Z2191⟩,⟨Z3080,(R Z7496 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u11 Z735 11),Z4617,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5834,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2339,(R Z6989 u89 89),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7613 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1015 u4 4),Z4916,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1860 68),(R (R Z6154 u55 55) u119 119),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2483 112),(R Z7118 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3500,Z7739,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3794,(R (R Z7827 u55 55) u119 119),(R u1 Z207 1)⟩,⟨Z1360,Z5286,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z6539,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R Z7441 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4247,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),Z5681,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2236,Z6710,Z2236,Z2236⟩,⟨Z3114,Z7536,Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4704,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z5871,Z1749,Z1749⟩,⟨(R u48 Z2363 48),Z7008,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3325,(R Z7688 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u85 Z1070 85),Z5061,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1893,Z6328,Z1893,Z1893⟩,⟨(R u113 Z2556 113),Z7134,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3560,Z7756,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z288,Z3842,Z288,Z288⟩,⟨(R (R Z1409 u75 75) u89 89),Z5357,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2133 u73 73),(R Z6584 u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2995,Z7458,Z2995,Z2995⟩⟩,⟨⟨Z621,Z4363,Z621,Z621⟩,⟨(R u96 Z1600 96),Z5706,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),Z6933,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),(R (R Z7561 u55 55) u119 119),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z907 u50 50),Z4757,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1796,Z6076,Z1796,Z1796⟩,⟨(R u48 Z2407 48),(R (R Z7031 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z7704 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1148,Z5137,Z1148,Z1148⟩,⟨Z1951,Z6374,Z1951,Z1951⟩,⟨(R (R Z2649 u50 50) u51 51),Z7151,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3637,(R Z7777 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3680,Z7797,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1221 32),Z5213,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2001 u55 55),Z6440,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2737,Z7398,Z2737,Z2737⟩⟩,⟨⟨(R Z326 u3 3),Z3875,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1457 96),Z5501,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2169 74),(R (R Z6638 u55 55) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3046,(R Z7481 u118 118),Z3046,Z3046⟩⟩,⟨⟨(R Z692 u10 10),Z4531,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1649 96),Z5788,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2326,(R Z6966 u118 118),Z2326,Z2326⟩,⟨Z3223,(R (R Z7601 u55 55) u119 119),Z3223,Z3223⟩⟩,⟨⟨Z980,Z4875,Z980,Z980⟩,⟨(R Z1843 u4 4),Z6132,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2471 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,(R (R Z7725 u89 89) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3760,(R (R Z7813 u55 55) u119 119),(R u68 Z184 68)⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨(R u48 Z2038 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7417,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R u68 Z385 68),Z4043,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1521 32),Z5617,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2203,(R Z6678 u118 118),Z2203,Z2203⟩,⟨Z3087,Z7500,Z3087,Z3087⟩⟩,⟨⟨(R u11 Z741 11),Z4632,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5852,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2343,Z6994,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7619 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u68 Z1021 68),Z4932,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R u49 Z2500 49),(R Z7122 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3506,(R (R Z7744 u55 55) u119 119),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z251,Z3811,(R (R (R Z7833 u55 55) u118 118) u119 119),Z251⟩,⟨Z1371,Z5293,Z1371,Z1371⟩,⟨(R u112 Z2074 112),(R Z6550 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7446,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u11 Z531 11),Z4296,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1560 96),Z5686,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2240 u75 75),Z6888,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3121,Z7540,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4715,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1759,Z5942,Z1759,Z1759⟩,⟨(R u112 Z2377 112),(R (R Z7012 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,(R (R Z7692 u89 89) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5067,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z6338,Z1899,Z1899⟩,⟨(R u113 Z2603 113),Z7139,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,(R Z7761 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3854,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z6592,Z2138,Z2138⟩,⟨Z2999,(R Z7463 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z633,Z4415,Z633,Z633⟩,⟨(R u96 Z1604 96),Z5726,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z6938,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,(R Z7579 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z927,Z4772,Z927,Z927⟩,⟨Z1800,(R Z6084 u118 118),Z1800,Z1800⟩,⟨(R u48 Z2411 48),Z7069,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3425,(R (R (R Z7708 u55 55) u89 89) u119 119),Z3425,Z3425⟩⟩,⟨⟨(R u85 Z1175 85),Z5144,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1959,Z6392,Z1959,Z1959⟩,⟨Z2663,Z7155,Z2663,Z2663⟩,⟨Z3644,Z7781,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3703,Z7801,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1236 96),Z5229,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,Z6448,Z2014,Z2014⟩,⟨Z2744,Z7403,Z2744,Z2744⟩⟩,⟨⟨Z344,Z3879,Z344,Z344⟩,⟨Z1478,Z5531,Z1478,Z1478⟩,⟨Z2176,Z6646,Z2176,Z2176⟩,⟨Z3050,(R (R Z7485 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨(R u74 Z702 74),Z4547,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1653 96),Z5810,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2331,Z6970,Z2331,Z2331⟩,⟨(R Z3236 u55 55),Z7605,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z985 u81 81),Z4882,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1847,Z6139,Z1847,Z1847⟩,⟨(R u112 Z2475 112),Z7097,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,(R Z7731 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3764,Z7817,(R u68 (R Z189 u66 66) 68)⟩,⟨(R Z1330 u10 10),Z5265,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2045 48),(R Z6524 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),Z7421,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z497 74),Z4148,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1531 32),Z5652,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u11 Z2209 11),(R Z6686 u118 118),(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3101,Z7522,Z3101,Z3101⟩⟩,⟨⟨Z764,Z4663,Z764,Z764⟩,⟨Z1723,Z5857,Z1723,Z1723⟩,⟨Z2347,Z6999,Z2347,Z2347⟩,⟨Z3317,(R (R (R Z7623 u55 55) u118 118) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1025 68),Z5007,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1879,Z6298,Z1879,Z1879⟩,⟨(R u113 Z2509 113),(R Z7126 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3514,Z7748,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z261,Z3823,(R (R Z7839 u55 55) u119 119),Z261⟩,⟨(R u11 Z1376 11),Z5304,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R Z2105 u9 9),Z6560,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2984,Z7450,Z2984,Z2984⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4311,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1575 32),Z5693,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),Z6893,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3130 u57 57),Z7546,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4723,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1763 u66 66),Z6046,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2387 112),(R (R Z7018 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,(R Z7696 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z1114,Z5071,Z1114,Z1114⟩,⟨(R (R Z1923 u69 69) u117 117),Z6346,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u113 Z2616 113),Z7143,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3616,Z7769,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R u32 Z1426 32),Z5389,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,Z6602,Z2144,Z2144⟩,⟨Z3018,(R Z7469 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z640 u9 9),Z4463,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1608 96),Z5741,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z6943,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3180,(R Z7585 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4778,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1811,Z6092,Z1811,Z1811⟩,⟨(R u112 Z2431 112),Z7075,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3432,(R Z7712 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u85 Z1188 85),Z5164,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1972,Z6412,Z1972,Z1972⟩,⟨Z2673,Z7161,Z2673,Z2673⟩,⟨Z3651,Z7785,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3710,Z7805,(R u65 Z127 65)⟩,⟨(R u96 Z1245 96),Z5247,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,(R Z6499 u89 89),Z2025,Z2025⟩,⟨Z2754,(R (R Z7407 u55 55) u119 119),Z2754,Z2754⟩⟩,⟨⟨(R Z348 u69 69),Z3884,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1501 85),Z5562,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u74 Z2180 74),(R (R Z6660 u55 55) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3055,Z7491,Z3055,Z3055⟩⟩,⟨⟨(R u74 Z714 74),Z4587,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1657 96),Z5823,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2335,(R Z6985 u89 89),Z2335,Z2335⟩,⟨Z3260,Z7609,Z3260,Z3260⟩⟩,⟨⟨Z990,Z4904,Z990,Z990⟩,⟨Z1856,Z6148,Z1856,Z1856⟩,⟨(R u112 Z2479 112),Z7101,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3493,Z7735,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3771,(R (R (R Z7823 u55 55) u118 118) u119 119),(R u1 Z195 1)⟩,⟨(R u74 Z1349 74),Z5272,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2058 112),(R Z6532 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),(R Z7437 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4212,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),Z5669,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2226,(R (R Z6698 u55 55) u119 119),Z2226,Z2226⟩,⟨Z3107,Z7532,Z3107,Z3107⟩⟩,⟨⟨(R Z773 u75 75),Z4692,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1733 u50 50),Z5862,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2359 48),(R Z7004 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3321,(R (R Z7628 u55 55) u119 119),Z3321,Z3321⟩⟩,⟨⟨Z1030,Z5053,Z1030,Z1030⟩,⟨Z1886,Z6314,Z1886,Z1886⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7130,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3553,Z7752,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z267,Z3829,(R Z7847 u118 118),Z267⟩,⟨Z1395,Z5312,Z1395,Z1395⟩,⟨Z2110,Z6574,Z2110,Z2110⟩,⟨Z2989,Z7454,Z2989,Z2989⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4352,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u32 Z1580 32),Z5697,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,(R Z7552 u118 118),Z3150,Z3150⟩⟩,⟨⟨Z894,Z4734,Z894,Z894⟩,⟨(R Z1787 u3 3),Z6062,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2402 48),(R Z7022 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,(R (R Z7700 u89 89) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u85 Z1126 85),Z5122,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1934,(R Z6360 u89 89),Z1934,Z1934⟩,⟨Z2645,(R Z7147 u118 118),Z2645,Z2645⟩,⟨Z3620,Z7773,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z308,Z3864,Z308,Z308⟩,⟨(R u96 Z1440 96),Z5405,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2158 u10 10),(R (R Z6616 u55 55) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3031,Z7473,Z3031,Z3031⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4491,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),Z5745,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2307,Z6951,Z2307,Z2307⟩,⟨Z3190,Z7590,Z3190,Z3190⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4840,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1815,Z6114,Z1815,Z1815⟩,⟨(R u112 Z2435 112),Z7079,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R Z7716 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u32 Z1206 32),Z5184,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1976 u118 118),Z6422,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2677,(R Z7165 u118 118),Z2677,Z2677⟩,⟨Z3660,(R Z7789 u118 118),Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34137 ok34137)
