import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35858 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8855148803294062952464) (lf 127550731649074) (lf 1204363)) (node (lf 134702859460773) (lf 1116988373421981742) (lf 134702859460773) (lf 134702859460773)) (node (lf 6040502355) (lf 1157552658589745188) (lf 6040502355) (lf 6040502355)) (node (lf 16577896691) (lf 909817289648668692) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 9371657643955939688476) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107373) (lf 1080966173472718906) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061472918) (lf 1157554862176436328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554793) (lf 9002749780780306956310) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990895282853224588) (lf 7527109338470707314718) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 47834058006599) (lf 10805583898) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 7453223273088327909388) (lf 1826911) (lf 1826911)) (node (lf 2105585) (lf 127550328553498) (lf 2105585) (lf 2105585))) (node (node (lf 3892690988) (lf 7600896322462261133356) (lf 3892690988) (lf 3892690988)) (node (lf 114912724082829) (lf 17247879188) (lf 114912724082829) (lf 114912724082829)) (node (lf 61579698176040) (lf 738668407570071566) (lf 61579698176040) (lf 61579698176040)) (node (lf 3375445) (lf 8707755005684329529380) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13423018128) (lf 837748703850086416) (lf 8560199085085080240196) (lf 13423018128)) (node (lf 12819292311) (lf 9372062981116543303732) (lf 12819292311) (lf 12819292311)) (node (lf 64327672045651) (lf 7382384673) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641074869) (lf 137447141163028) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 6863008536317934354460) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325111) (lf 9372026963314640552008) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 141304022384750) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791643) (lf 9076680872263355498518) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 105014031999119) (lf 8855364983772758523934) (lf 105014031999119) (lf 105014031999119)) (node (lf 57730333745221) (lf 738678858970333196) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114587343) (lf 7305793435686459179020) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 1044943972181000218) (lf 3473689) (lf 3473689))) (node (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 141297311399958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 78072707956750) (lf 16846266603) (lf 16846266603)) (node (lf 3482023) (lf 9076743930354720194596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112709673787531) (lf 5829873772398985314328) (lf 8560199086184591867974) (lf 112709673787531)) (node (lf 12416622761) (lf 9371909859828724056118) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 1157559257807093828) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538391) (lf 1126008766681628692) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782210711) (lf 918820094212669468) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 1144026463994871884) (lf 1564861) (lf 1564861)) (node (lf 67626072629275) (lf 76967558938636) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366077) (lf 9224281846451064619030) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 28590255439909) (lf 7600842277067709333544) (lf 28590255439909) (lf 28590255439909)) (node (lf 8560262142083443769540) (lf 1157507577135939598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105567) (lf 9076842996352382992396) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 1126027458379579418) (lf 3522857) (lf 3522857))) (node (node (lf 3288719377) (lf 7527109347266800336942) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 111061479538714) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 9224263827654508593166) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539325) (lf 9224480012531250675748) (lf 3539325) (lf 3539325)))) (node (node (node (lf 43433863667727) (lf 9372026936926361485336) (lf 9224434997425697816650) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 918836586887086138) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 1157552661139882058) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957162926262) (lf 882787994900316182) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738724379) (lf 6862963501421172195358) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 981902374833176662) (lf 1614019) (lf 1614019)) (node (lf 6241869909) (lf 8707538819708075819020) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 9224480004834669281302) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1333122668064800809) (lf 981877086065737768) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 8043708269824413548682) (lf 1157562552718147598) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925315) (lf 7231799294908138962958) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 90167335862308) (lf 3408193) (lf 3408193))) (node (node (lf 32439284441139) (lf 8855364992568851546158) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 137449758998554) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946257) (lf 1125982378402168852) (lf 62129856946257) (lf 62129856946257)) (node (lf 5756068777307456864272) (lf 1107994367903711282) (lf 5756068777307456864272) (lf 5756068777307456864272))))) (node (node (node (node (lf 172045) (lf 6862963493724590800912) (lf 134148204118066) (lf 172045)) (node (lf 134152768102564) (lf 8043618184630142189620) (lf 134152768102564) (lf 134152768102564)) (node (lf 120410819158163) (lf 1098968476816801825) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 90167335747604) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090458612408332) (lf 6862963500321660567580) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12684992669) (lf 1144016568390221882) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 1126027460996972648) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812360920) (lf 909809593067388950) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52228882915351) (lf 8043618172535514284062) (lf 52228882915351) (lf 52228882915351)) (node (lf 5771952199) (lf 141303082745889) (lf 5771952199) (lf 5771952199)) (node (lf 6376087583) (lf 738667312084975628) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 135247849472026) (lf 3482023) (lf 3482023))) (node (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 141304022384660) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404841) (lf 8560027918612425900046) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473755) (lf 9224263839749136498724) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597722763) (lf 9371864802941729341456) (lf 9224281871739832057924) (lf 9597722763)) (node (lf 3825655861) (lf 8043618185729653817398) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 141303753916466) (lf 64327672045637) (lf 64327672045637)) (node (lf 134706416484532) (lf 1044942872669356052) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 47830836387863) (lf 7379535384781250838556) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 8855365009061525962828) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 1157562559697469558) (lf 1794139) (lf 1794139)) (node (lf 1144052310303654106) (lf 8560181045397803286550) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 8191210140627843072142) (lf 9371900839435329765406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614661) (lf 1157533965281181708) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 9076680866765797359628) (lf 778329) (lf 778329)) (node (lf 3391773) (lf 1107994367903711258) (lf 3391773) (lf 3391773))) (node (node (lf 1062946280693858444) (lf 981879285088993324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232104534087) (lf 1157562553255018518) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941613) (lf 7305793436785970806798) (lf 1941613) (lf 1941613)) (node (lf 3408249) (lf 9003056033251550101540) (lf 3408249) (lf 3408249)))) (node (node (node (lf 95118293082253) (lf 6862900447727854010392) (lf 8707809067571555745862) (lf 95118293082253)) (node (lf 16711622825) (lf 9372026953419035902006) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269854716100) (lf 1157536168196784198) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672183) (lf 1098989367538040852) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963870386419859607) (lf 8043735265026314502172) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105535) (lf 981897976786665550) (lf 2105535) (lf 2105535)) (node (lf 138003542139091) (lf 891789696731086860) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 9224317875248083648534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12080971941) (lf 8043618178033072422952) (lf 12080971941) (lf 12080971941)) (node (lf 5235114059) (lf 1157515273717448718) (lf 5235114059) (lf 5235114059)) (node (lf 2105565) (lf 675618010907705358) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 134148204118042) (lf 3359023) (lf 3359023))) (node (node (lf 3288670225) (lf 9150422825756193669166) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 127550328414234) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307833036972) (lf 1062927584767868942) (lf 130307833036972) (lf 130307833036972)) (node (lf 3506559) (lf 1044942872669356082) (lf 3506559) (lf 3506559)))) (node (node (node (lf 113810124972175) (lf 6641539521041959993372) (lf 1098993765584846930) (lf 113810124972175)) (node (lf 16778756283) (lf 927843786141843514) (lf 16778756283) (lf 16778756283)) (node (lf 122609976631495) (lf 1157559258209747018) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393817) (lf 1062931982679490582) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 49481915809819) (lf 9371720695450234617886) (lf 49481915809819) (lf 49481915809819)) (node (lf 1613893) (lf 9372026971011221946454) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 76969169600524) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889919) (lf 909817289648668698) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384613) (lf 6862972516317008347180) (lf 1384613) (lf 1384613)) (node (lf 1679437) (lf 90170758299668) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 9076473702282449567758) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 7305793448880598712356) (lf 3522881) (lf 3522881))) (node (node (lf 3892756531) (lf 9150539919346505515054) (lf 3892756531) (lf 3892756531)) (node (lf 14027448465) (lf 882795697723179044) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 108856348983316) (lf 62129722695761) (lf 62129722695761)) (node (lf 5829873768000938803216) (lf 1062960569982206002) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 565269) (lf 9371720687753653223440) (lf 7748524331441874059332) (lf 565269)) (node (lf 65424767508531) (lf 9371864822732938641460) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929206034056162730178) (lf 1125990077601628196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 108856349179924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14026940557) (lf 9371720694350722990108) (lf 14026940557) (lf 14026940557)) (node (lf 4228341791) (lf 8855365006862502707272) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 1108015261510713452) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 82470754467862) (lf 2056315) (lf 2056315))) (node (node (lf 34636696838159) (lf 9371783745845017919518) (lf 34636696838159) (lf 34636696838159)) (node (lf 963883583378350274) (lf 141303753916449) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523603999) (lf 882782497342373900) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 1044942872669356058) (lf 3375377) (lf 3375377))) (node (node (lf 7315365933) (lf 8043699245025388494892) (lf 7315365933) (lf 7315365933)) (node (lf 130306155323533) (lf 1157532866440626198) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803241) (lf 9076536752677232869390) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440993) (lf 909817292064899108) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155085) (lf 981863891926204432) (lf 9224416979728653418564) (lf 1155085)) (node (lf 8120639541) (lf 9371783759039157452854) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 891820487016497220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511223) (lf 1107993268392067092) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615582834835) (lf 8855274910680699322396) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325167) (lf 8855419052257054507084) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195859) (lf 639588116256112652) (lf 67626341195859) (lf 67626341195859)) (node (lf 1130536563082215610) (lf 9076689879462610255894) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 270361) (lf 981871588507598878) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 1157554856002420748) (lf 128107668906183) (lf 128107668906183)) (node (lf 729169) (lf 8560181039900245147660) (lf 729169) (lf 729169)) (node (lf 3522845) (lf 115456103563290) (lf 3522845) (lf 3522845))) (node (node (lf 1433647) (lf 1116987273910353964) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 17247387674) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 882783599672721422) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506553) (lf 9003074047650059616292) (lf 3506553) (lf 3506553)))) (node (node (node (lf 774704907479523466) (lf 9371720692151699734552) (lf 1062958371093446726) (lf 774704907479523466)) (node (lf 4228341811) (lf 8043681238323460374586) (lf 4228341811) (lf 4228341811)) (node (lf 48934106587159) (lf 1157554859894734918) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323415) (lf 115456103563284) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84628054252200188107210772) (lf 9150566931048665137180) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105533) (lf 9372026966613175435342) (lf 2105533) (lf 2105533)) (node (lf 138003676356811) (lf 76973196083212) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243728991) (lf 1062931982814380054) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 15503646889) (lf 7896107275837910876200) (lf 15503646889) (lf 15503646889)) (node (lf 129206509478091) (lf 1157533965415399438) (lf 129206509478091) (lf 129206509478091)) (node (lf 1777825) (lf 882783596853755918) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 1126034055449444378) (lf 3424565) (lf 3424565))) (node (node (lf 11879702697) (lf 8855337970971087274030) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 141303082745882) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 738672804676943892) (lf 62129856700463) (lf 62129856700463)) (node (lf 1144021519950659638) (lf 1107993268392067122) (lf 1144021519950659638) (lf 1144021519950659638)))) (node (node (node (lf 113811198697611) (lf 7526983236581629083676) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094124061) (lf 8043744288718243676218) (lf 4094124061) (lf 4094124061)) (node (lf 118211661586583) (lf 1157554860700041298) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 1125982378402201622) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51129237069845) (lf 8855220868584682405918) (lf 51129237069845) (lf 51129237069845)) (node (lf 5704884293) (lf 9372026973210245202010) (lf 5704884293) (lf 5704884293)) (node (lf 6241755165) (lf 1044912086343434252) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708849987774) (lf 90167335747610) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1515689) (lf 9371729710346070769708) (lf 1515689) (lf 1515689)) (node (lf 42336231399437) (lf 141300398063636) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892551) (lf 882783596853805070) (lf 1892551) (lf 1892551)) (node (lf 3424585) (lf 8707745998485074772004) (lf 3424585) (lf 3424585))) (node (node (lf 29140480991253) (lf 9371909855430677545006) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 1157533966891794468) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 129749620047892) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 7600761199080276983824) (lf 1126010965704917042) (lf 7600761199080276983824) (lf 7600761199080276983824))))) (node (node (node (node (lf 13490135185) (lf 7896026197850478526480) (lf 9002902928456405270596) (lf 13490135185)) (node (lf 93696104730989123407855638) (lf 8855419039062914973748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056095482002) (lf 141300800766002) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68177774944340) (lf 129749620244500) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 1946361877) (lf 9371729701549977747484) (lf 1946361877) (lf 1946361877)) (node (lf 8523341879) (lf 9150548940839411433544) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 134148204118049) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 7305793441184017317910) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664234464075638292494) (lf 8855355976573503766558) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1646665) (lf 141296639574028) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 1044912086343630860) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 1107993268392067098) (lf 3490065) (lf 3490065))) (node (node (lf 130304007577765) (lf 9371864818334892130348) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 1157552657650221078) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117024664621465768) (lf 909805195020877838) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3539297) (lf 8560235096289913225252) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42333143965709) (lf 9372026932528314974224) (lf 1098986069003452484) (lf 42333143965709)) (node (lf 12416639157) (lf 7896134305132256542774) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 1157552660737228868) (lf 121510330785989) (lf 121510330785989)) (node (lf 69277286588470) (lf 1062958370958917652) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 118209782161559) (lf 8043681221830785957916) (lf 118209782161559) (lf 118209782161559)) (node (lf 499761) (lf 1080976069077368908) (lf 499761) (lf 499761)) (node (lf 67626341195803) (lf 639588120282644492) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 8707773012386257649686) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319065) (lf 9372026940224896368670) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 1125988426924900364) (lf 14027399365) (lf 14027399365)) (node (lf 106390194915959185433296928) (lf 9076689873965052117004) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 1062977062656868378) (lf 3522847) (lf 3522847))) (node (node (lf 11142328850567662002190) (lf 9371756733043346669614) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300615) (lf 141300398063642) (lf 114912858300615) (lf 114912858300615)) (node (lf 68177036410924) (lf 7748524301755060109326) (lf 68177036410924) (lf 68177036410924)) (node (lf 3416479) (lf 1107975676206366756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171471) (lf 9371783742546483036184) (lf 1126008766681956422) (lf 1171471)) (node (lf 3959840795) (lf 9371846811632964010042) (lf 3959840795) (lf 3959840795)) (node (lf 47834326425623) (lf 1157560357452955718) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968363734) (lf 135247849963540) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14563877015) (lf 9372062967922403770396) (lf 14563877015) (lf 14563877015)) (node (lf 1450145) (lf 9150666041026793046100) (lf 1450145) (lf 1450145)) (node (lf 1126021967399051474) (lf 675616911664529420) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 69826975227999) (lf 1107967979624972310) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 15436529838) (lf 8855364989270316662824) (lf 15436529838) (lf 15436529838)) (node (lf 129206375243915) (lf 1157554856136638478) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925351) (lf 78072707710990) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 909817289648783396) (lf 3359035) (lf 3359035))) (node (node (lf 11879686289) (lf 8855355985369596788782) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 134151224066074) (lf 7583965261) (lf 7583965261)) (node (lf 61580100878382) (lf 1062931982679457812) (lf 61580100878382) (lf 61580100878382)) (node (lf 131954482577520) (lf 1044943972181000242) (lf 131954482577520) (lf 131954482577520)))) (node (node (node (lf 927837190414786698) (lf 8043492070646436053020) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094009373) (lf 9150566947541339553850) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571270) (lf 141301337931858) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943288) (lf 7453223278585886048278) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 6863008537417445982238) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112163609419970) (lf 1117024657305698416) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832853149) (lf 1125976880844062732) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 107756703334426) (lf 1056889) (lf 1056889))) (node (node (lf 12416524453) (lf 8855247897879028072492) (lf 12416524453) (lf 12416524453)) (node (lf 59928551661581) (lf 141301337702420) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 1044913185855062030) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 9224254832549881741348) (lf 3391821) (lf 3391821))) (node (node (lf 64324987297813) (lf 9371927869829187059758) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 945846092506480676) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011597586608) (lf 137447140966420) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 702640715028725776) (lf 1098993765584617522) (lf 702640715028725776) (lf 702640715028725776)))))) (node (node (node (node (node (lf 1597579) (lf 711647914283483152) (lf 129749754937394) (lf 1597579)) (node (lf 103366442524836) (lf 9372062977818008420398) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410953392339) (lf 1157554857613033508) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 945846087204503572) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898509) (lf 6862945485923151052828) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107357) (lf 9372026955618059157562) (lf 12685107357) (lf 12685107357)) (node (lf 9076798001593970114710) (lf 141302814326888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554777) (lf 9224110709665224228886) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224588) (lf 7600896314765679738910) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 47284235075655) (lf 141300398063649) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376087639) (lf 7748371178268217606156) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 129749620244506) (lf 3416479) (lf 3416479))) (node (node (lf 376876) (lf 8043618180232095678508) (lf 376876) (lf 376876)) (node (lf 121509793849541) (lf 141303619682324) (lf 121509793849541) (lf 121509793849541)) (node (lf 65977744687144) (lf 7231862345302922264590) (lf 65977744687144) (lf 65977744687144)) (node (lf 3391829) (lf 891802893555384356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13423149200) (lf 9371783738148436525072) (lf 8707773037675025088580) (lf 13423149200)) (node (lf 16577454263) (lf 1144013269855338548) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158341) (lf 8657944626) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885498580) (lf 891820483057057812) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5704687637) (lf 7896026204447548293148) (lf 5704687637) (lf 5704687637)) (node (lf 12819325103) (lf 9372062992111659581512) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 1157560360539963508) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791611) (lf 9224254824853300346902) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 999887088878010510) (lf 927828392979054622) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12101460473106039095364) (lf 1157515273583230988) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14966972575) (lf 8707745985290935238668) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 1062958370958917658) (lf 3490073) (lf 3490073))) (node (node (lf 130304812884109) (lf 9150548925446248644652) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1098966829831716886) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1098956382189010958) (lf 15906726091) (lf 15906726091)) (node (lf 3506545) (lf 9224317882944665042980) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95118293049483) (lf 6862891440528599253016) (lf 8707773038774536716358) (lf 95118293049483)) (node (lf 12416622745) (lf 981884782647132214) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 1157560357318737988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775538359) (lf 945866977925742612) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 819742003801809042) (lf 9371864809538799108124) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564857) (lf 8855401038958056620110) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 738667307118788620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 8560235088593331830806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413531813) (lf 8855220874082240544808) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 88520215707662) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 9003074034455920082956) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 129749754937370) (lf 3391789) (lf 3391789))) (node (node (lf 7583703087) (lf 7600896323561772761134) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 141300800765978) (lf 122609439694991) (lf 122609439694991)) (node (lf 131957302051020) (lf 9224281842053018107918) (lf 131957302051020) (lf 131957302051020)) (node (lf 3359103) (lf 891820483057057842) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42884040622095) (lf 1143997876692549656) (lf 1107996566927294538) (lf 42884040622095)) (node (lf 12752224443) (lf 9371864826031473524794) (lf 12752224443) (lf 12752224443)) (node (lf 119311441748119) (lf 1157554860163170378) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372058511608756486326) (lf 891795194289274902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738740763) (lf 7527046288075924013086) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630403) (lf 9371927891819419615318) (lf 1630403) (lf 1630403)) (node (lf 6241869901) (lf 675616917301673996) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186097745982) (lf 90163309215770) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10920940896786848227364) (lf 9371927866530652176424) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8634004080183119200394) (lf 141297310679060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990851) (lf 7305586271203111387150) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 1098968476816916516) (lf 3440961) (lf 3440961))) (node (node (lf 31889461510195) (lf 9150512897748741242926) (lf 31889461510195) (lf 31889461510195)) (node (lf 14027448525) (lf 141304022384666) (lf 14027448525) (lf 14027448525)) (node (lf 62129856946225) (lf 90162369609748) (lf 62129856946225) (lf 62129856946225)) (node (lf 6346364587667236257808) (lf 1126008766681628722) (lf 6346364587667236257808) (lf 6346364587667236257808))))) (node (node (node (node (lf 303117) (lf 7527046280379342618640) (lf 135247849963570) (lf 303117)) (node (lf 134153036538020) (lf 9150422829054728552500) (lf 134153036538020) (lf 134153036538020)) (node (lf 120410953375891) (lf 1098968477689872420) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 1107975676205760532) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 7527046286976412385308) (lf 9731956877) (lf 9731956877)) (node (lf 851282596235411612) (lf 8855355999663247949896) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 8120901717) (lf 1157562558757945448) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 945838390623223830) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696870927) (lf 8855274911780210950174) (lf 34636696870927) (lf 34636696870927)) (node (lf 5772001351) (lf 17247879201) (lf 5772001351) (lf 5772001351)) (node (lf 8523604055) (lf 9002749775282748817420) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 137447141163034) (lf 3514795) (lf 3514795))) (node (node (lf 7315267629) (lf 9371846803936382615596) (lf 7315267629) (lf 7315267629)) (node (lf 130305886871693) (lf 88520752578582) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915977) (lf 8707601871202370748430) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539291) (lf 7748542328248197529636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624254603) (lf 8043708236831480463376) (lf 945863681269973060) (lf 13624254603)) (node (lf 3825655833) (lf 8855274924974350483510) (lf 3825655833) (lf 3825655833)) (node (lf 51132995510293) (lf 137449758998578) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885252788) (lf 1062957271447273492) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 47832447000599) (lf 7527109337371195686940) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 927853681746493516) (lf 12819292319) (lf 12819292319)) (node (lf 51133398278219) (lf 639588114242846732) (lf 51133398278219) (lf 51133398278219)) (node (lf 1144052310303654074) (lf 8707754997987748134934) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1318945) (lf 8043744273325080887326) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 1157536164304470028) (lf 119310502125765) (lf 119310502125765)) (node (lf 778273) (lf 9224254819355742208012) (lf 778273) (lf 778273)) (node (lf 3440925) (lf 1126008766681628698) (lf 3440925) (lf 3440925))) (node (node (lf 1062952877965025420) (lf 9371927868729675431980) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556295) (lf 90170758299674) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 7453367389375915655182) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424633) (lf 9076843009546522525732) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112710479126669) (lf 8043492068447412797464) (lf 9224317901636362715206) (lf 112710479126669)) (node (lf 16711622809) (lf 1116992771468492854) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 1157540566243360838) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1107996566926999572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419851410) (lf 9371900838335818137628) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548473) (lf 9371927887421373104206) (lf 1548473) (lf 1548473)) (node (lf 138003542139083) (lf 909804095509004300) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 1044917584304865302) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12081004709) (lf 837761897989619752) (lf 12081004709) (lf 12081004709)) (node (lf 6040420427) (lf 882794047180668942) (lf 6040420427) (lf 6040420427)) (node (lf 1810593) (lf 78067070566414) (lf 1810593) (lf 1810593)) (node (lf 3457327) (lf 135247849963546) (lf 3457327) (lf 3457327))) (node (node (lf 7583703081) (lf 837765196524503086) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 127554154201114) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 131957301805228) (lf 1107963581578461198) (lf 131957301805228) (lf 131957301805228)) (node (lf 3539327) (lf 1062957271447273522) (lf 3539327) (lf 3539327)))) (node (node (node (lf 113811198713999) (lf 6715326497336932417564) (lf 9224480052113669275756) (lf 113811198713999)) (node (lf 16778772667) (lf 9371873833230728282170) (lf 16778772667) (lf 16778772667)) (node (lf 135804653068499) (lf 1157560357721391178) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393785) (lf 82470754271254) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 6862972508620426952734) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1117010363654537302) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 882782497342177292) (lf 8389369941) (lf 8389369941)) (node (lf 140204578693311) (lf 945846087204503578) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 15637749925) (lf 7600842279266732589100) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162635) (lf 141298250317844) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908967) (lf 9224047654872394416142) (lf 1908967) (lf 1908967)) (node (lf 3547567) (lf 7453367401470543560740) (lf 3547567) (lf 3547567))) (node (node (lf 1482805) (lf 954858786836348974) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 882795695575695396) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695729) (lf 111055640674324) (lf 62129722695729) (lf 62129722695729)) (node (lf 6346382602065745772560) (lf 111058056986674) (lf 6346382602065745772560) (lf 6346382602065745772560))))) (node (node (node (node (lf 565285) (lf 7600842263873569800208) (lf 8560181070686570725444) (lf 565285)) (node (lf 65425170161715) (lf 8855364995867386429492) (lf 65425170161715) (lf 65425170161715)) (node (lf 8043744303020015894674) (lf 1157562554194542628) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 111055640870932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850316) (lf 7600842270470639566876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 9150512912042392404040) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1157560360003092588) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 1098960780235522070) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882882575) (lf 8043681222930297585694) (lf 52228882882575) (lf 52228882882575)) (node (lf 1035941177416278210) (lf 141304022384673) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 14967070935) (lf 891789696731332620) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 1062957271447273498) (lf 3408145) (lf 3408145))) (node (node (lf 7315234829) (lf 8855355984270085161004) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629957) (lf 1157533965952270358) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789159081) (lf 9224110705267177717774) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473761) (lf 9002920925262728740900) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1946296333) (lf 9371927853336512643088) (lf 1062957271581818948) (lf 1946296333)) (node (lf 3825541145) (lf 9371846809433940754486) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 1157533969039278148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440148023) (lf 1126007667169984532) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118207768879251) (lf 9150422815860589019164) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325151) (lf 981896877275037772) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 7231763265011608305676) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372076526007534436538) (lf 9224263832052555104278) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270353) (lf 9371927861033094037534) (lf 270353) (lf 270353)) (node (lf 14564270279) (lf 141296640311308) (lf 14564270279) (lf 14564270279)) (node (lf 1056857) (lf 8707754992490189996044) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 1098993765584617498) (lf 3359007) (lf 3359007))) (node (node (lf 7449485359) (lf 9372062976718496792620) (lf 7449485359) (lf 7449485359)) (node (lf 61028197523471) (lf 107756703195162) (lf 61028197523471) (lf 61028197523471)) (node (lf 68177238007884) (lf 9076680867865308987406) (lf 68177238007884) (lf 68177238007884)) (node (lf 3539321) (lf 9076861023945032040484) (lf 3539321) (lf 3539321)))) (node (node (node (lf 918820095555379338) (lf 7600842268271616311320) (lf 9224434995226674561094) (lf 918820095555379338)) (node (lf 34638576115739) (lf 8855337977568157040698) (lf 34638576115739) (lf 34638576115739)) (node (lf 65427317907539) (lf 108862456578118) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310323383) (lf 1126015363751493652) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028833030774806) (lf 981870488995971100) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1515697) (lf 9372062995410194464846) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 1098955282677137420) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243728959) (lf 9003074039953478221846) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12215238824) (lf 9371846801737359360040) (lf 12215238824) (lf 12215238824)) (node (lf 113813212455051) (lf 1157536164438687758) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105553) (lf 891790796242714638) (lf 2105553) (lf 2105553)) (node (lf 3359031) (lf 1126035154961088538) (lf 3359031) (lf 3359031))) (node (node (lf 11879702673) (lf 9150485876150976970798) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 7382245402) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 82466727706644) (lf 69826438094895) (lf 69826438094895)) (node (lf 981891933633462330) (lf 1126007667169984562) (lf 981891933633462330) (lf 981891933633462330)))) (node (node (node (lf 113811198828687) (lf 7600770212876601507868) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 963872583160873018) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164759) (lf 115456103563297) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 738672805616582678) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025421) (lf 783713204902936606) (lf 33537051025421) (lf 33537051025421)) (node (lf 46184589230149) (lf 1117012562677792858) (lf 46184589230149) (lf 46184589230149)) (node (lf 8389369885) (lf 76973196132364) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 1098968476816801818) (lf 2105473) (lf 2105473))) (node (node (lf 15637881001) (lf 6862999537914772619308) (lf 15637881001) (lf 15637881001)) (node (lf 59929625469003) (lf 141300532297748) (lf 59929625469003) (lf 59929625469003)) (node (lf 1908841) (lf 891790796242763790) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 882795694300626980) (lf 3457353) (lf 3457353))) (node (node (lf 64324987412517) (lf 8855419035764380090414) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 909817295487451172) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 7382188052) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 7895909104260166680592) (lf 1044950569250865202) (lf 7895909104260166680592) (lf 7895909104260166680592))))) (node (node (node (node (lf 13490266257) (lf 9371765723749927010320) (lf 9076689904751377694788) (lf 13490266257)) (node (lf 11437512784544570728470) (lf 981883683135504436) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1744981) (lf 141301337702450) (lf 1744981) (lf 1744981)) (node (lf 65978550091828) (lf 7382384660) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 29139004497941) (lf 6862999529118679597084) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 981894678251782216) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 141303619682414) (lf 14564384921) (lf 14564384921)) (node (lf 69277555056698) (lf 7453367393773962166294) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 86441664369572614550798358) (lf 918821193724297246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259987013) (lf 1157507577001721868) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038159) (lf 1062926485121548300) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 1126007667169984538) (lf 3522833) (lf 3522833))) (node (node (lf 130304007577741) (lf 8855364991469339918380) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1062938032812687382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110232232) (lf 945833992576712718) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408241) (lf 8707809048879858073636) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42334217707533) (lf 1116971880747565072) (lf 1107993268392411204) (lf 42334217707533)) (node (lf 12416639145) (lf 9371873831031705026614) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 1157554859760517188) (lf 134705007206611) (lf 134705007206611)) (node (lf 65978684325942) (lf 108859033698324) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 100615985488019) (lf 9371846795140289593372) (lf 100615985488019) (lf 100615985488019)) (node (lf 466993) (lf 9372026965513663807564) (lf 466993) (lf 466993)) (node (lf 67626072694859) (lf 9076437672385918910476) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019293) (lf 909809595483504662) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319057) (lf 1116979577328959518) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 1157562552583929868) (lf 14564270277) (lf 14564270277)) (node (lf 1827037) (lf 9224263826554996965388) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 127550731649050) (lf 3424553) (lf 3424553))) (node (node (lf 11879702671) (lf 6863008546213539004462) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 108856349040666) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 8560181040999756775438) (lf 132507057873101) (lf 132507057873101)) (node (lf 3441021) (lf 1125990074984284196) (lf 3441021) (lf 3441021)))) (node (node (node (lf 25840603766799) (lf 9371864807339775852568) (lf 9224471024023693590598) (lf 25840603766799)) (node (lf 8254873651) (lf 8043699252721969889338) (lf 8254873651) (lf 8254873651)) (node (lf 65426781003799) (lf 1157562556476244038) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363702) (lf 137447141654548) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972878685320454294) (lf 1144000075715805212) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105521) (lf 1080980467123880020) (lf 2105521) (lf 2105521)) (node (lf 1126021967399051466) (lf 6051207673089068548108) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69826975227967) (lf 1125982378402889750) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1384489) (lf 9150512894450206359592) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 141296774529038) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990887) (lf 1107963581577723918) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 945846087204618276) (lf 3391803) (lf 3391803))) (node (node (lf 16174686381) (lf 9371864819434403758126) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 141303619682330) (lf 5436448785) (lf 5436448785)) (node (lf 69276682272814) (lf 82470754238484) (lf 69276682272814) (lf 69276682272814)) (node (lf 1144046259834699888) (lf 1062958370958917682) (lf 1144046259834699888) (lf 1144046259834699888)))) (node (node (node (lf 927837191354318991) (lf 8855148809891132719132) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 981886981670387770) (lf 8389107757) (lf 8389107757)) (node (lf 8191327264458147414166) (lf 1157559258746617938) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 7748371183765775745046) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 8043600158137004769310) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561655931074) (lf 9372063014101892137072) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832804045) (lf 738667308058443788) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 108856349179930) (lf 1056881) (lf 1056881))) (node (node (lf 15637749925) (lf 9150395803058917769260) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 141302814277652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 78072707760142) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457357) (lf 7453376408669798318116) (lf 3457357) (lf 3457357))) (node (node (lf 93091568025198314593337364) (lf 9150666020136072118318) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 49483795300435) (lf 945846090358997028) (lf 49483795300435) (lf 49483795300435)) (node (lf 1153054011597390000) (lf 90163309215764) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 9371648630159615164432) (lf 1108000964973576242) (lf 9371648630159615164432) (lf 9371648630159615164432)))))) (node (node (node (node (node (lf 1597587) (lf 9371657637358869921808) (lf 1108015258624950322) (lf 1597587)) (node (lf 1098981675520925860) (lf 1144009971320455214) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605092925651) (lf 90170758905892) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662547) (lf 1044925280483049492) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 8043537106642709839900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 1116994970491748410) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 1157559260223012968) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238745) (lf 882787994900512790) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 17044242358287) (lf 7822257243650597011486) (lf 17044242358287) (lf 17044242358287)) (node (lf 47284235075655) (lf 141300800765985) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376087631) (lf 8560027917512914272268) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 7382384666) (lf 3449251) (lf 3449251))) (node (node (lf 475180) (lf 8855274919476792344620) (lf 475180) (lf 475180)) (node (lf 130305886871749) (lf 141303753916436) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 7305649321597894688782) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424597) (lf 9002902910864219226148) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13423149208) (lf 9371846788543219826704) (lf 9002920942854914785348) (lf 13423149208)) (node (lf 16577388695) (lf 7379535399074901999670) (lf 16577388695) (lf 16577388695)) (node (lf 46734814781461) (lf 17247879218) (lf 46734814781461) (lf 46734814781461)) (node (lf 136355885498548) (lf 909834881834975252) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1144024264971616328) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1157562559563251828) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 7453376400973216923670) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 999903581619609750) (lf 9371873817837565493278) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12101532535098593321030) (lf 882794047046451212) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 17114587295) (lf 882782500161093644) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 108859033698330) (lf 3522841) (lf 3522841))) (node (node (lf 846773498580074636) (lf 9371909854331165917228) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 1157560354231730198) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 1107963581577969678) (lf 16846250187) (lf 16846250187)) (node (lf 3539313) (lf 8707908128071660404772) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112710479093899) (lf 8043483061248158040088) (lf 909835983762571334) (lf 112710479093899)) (node (lf 16711622837) (lf 9371927874227233570870) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 1157562556342026308) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672231) (lf 1062960569982205972) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 963857191877664914) (lf 8043708243428550230044) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564849) (lf 9150548944137946316878) (lf 1564849) (lf 1564849)) (node (lf 104576584825608357357895706) (lf 76969169551372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 8707809041183276679190) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 98967590600869) (lf 9150368779262130241576) (lf 98967590600869) (lf 98967590600869)) (node (lf 50033081294923) (lf 141296773840910) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 9076861010750892507148) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 1099008059235991578) (lf 3457325) (lf 3457325))) (node (node (lf 3288702993) (lf 8043618181331607306286) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 115459526115354) (lf 122609439662223) (lf 122609439662223)) (node (lf 131957302050988) (lf 8707908115977032499214) (lf 131957302050988) (lf 131957302050988)) (node (lf 3383707) (lf 909834881834975282) (lf 3383707) (lf 3383707)))) (node (node (node (lf 96216999387275) (lf 6198817663272125448220) (lf 1044950569653698642) (lf 96216999387275)) (node (lf 137451705696443) (lf 8043708259921224646714) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415303) (lf 111061479833674) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 945838390623027222) (lf 2039929) (lf 2039929))) (node (node (lf 49480036745243) (lf 8043555122140730982430) (lf 49480036745243) (lf 49480036745243)) (node (lf 1663171) (lf 9150666042126304673878) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 9076473701182937939980) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711701987074490430) (lf 882795691481792538) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879653541) (lf 9372026945722454507560) (lf 11879653541) (lf 11879653541)) (node (lf 8634058123378647646346) (lf 10804740116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 133056612319426) (lf 7453160223793056235534) (lf 133056612319426) (lf 133056612319426)) (node (lf 3473729) (lf 1107975676205875236) (lf 3473729) (lf 3473729))) (node (node (lf 3624304691) (lf 927837189072076846) (lf 3624304691) (lf 3624304691)) (node (lf 14027448521) (lf 141298250432548) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 3355656212) (lf 62129856913489) (lf 62129856913489)) (node (lf 7600743184681767469072) (lf 945866977925742642) (lf 7600743184681767469072) (lf 7600743184681767469072))))) (node (node (node (node (lf 565261) (lf 8043555114444149587984) (lf 1126035154961088562) (lf 565261)) (node (lf 1098981675520925860) (lf 837768495059386420) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605092909203) (lf 1157559255659610148) (lf 133605092909203) (lf 133605092909203)) (node (lf 1126035163149394130) (lf 1125990074983677972) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 11879456911) (lf 8043555121041219354652) (lf 11879456911) (lf 11879456911)) (node (lf 4228341815) (lf 918844283468480584) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 141303082762348) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302006923448) (lf 1044917583901769750) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52228882915343) (lf 9150422816960100646942) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 141303619682337) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 9076536751577721241612) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 891820483057057818) (lf 3547567) (lf 3547567))) (node (node (lf 3020201997) (lf 7600977387255553949740) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 141297310711830) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 738668411596603406) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375457) (lf 8560199067492894195748) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624270987) (lf 8855364976076177129488) (lf 1044942873072304196) (lf 13624270987)) (node (lf 8120639543) (lf 9150422830154240180278) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045589) (lf 141304022384690) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 107759522054164) (lf 2023543) (lf 2023543))) (node (node (lf 47281013456919) (lf 7896044218846057807900) (lf 47281013456919) (lf 47281013456919)) (node (lf 17114325175) (lf 9371873843126332932172) (lf 17114325175) (lf 17114325175)) (node (lf 51133398212635) (lf 5534662810227242549260) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052310303523002) (lf 891795196973989910) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 270367) (lf 8855419026968287068190) (lf 270367) (lf 270367)) (node (lf 128106595147973) (lf 1157540562351046668) (lf 128106595147973) (lf 128106595147973)) (node (lf 761945) (lf 7453376395475658784780) (lf 761945) (lf 761945)) (node (lf 3473693) (lf 1044950569250865178) (lf 3473693) (lf 3473693))) (node (node (lf 1062952877763625100) (lf 9150666019036560490540) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 141298250317850) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 7748515294555805351950) (lf 68727060930605) (lf 68727060930605)) (node (lf 3449251) (lf 9224416962136467374116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552868493) (lf 9371657641756916432920) (lf 1044943972583931974) (lf 112711552868493)) (node (lf 1531963) (lf 9372062982216054931510) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 1157552660871446598) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310421719) (lf 1126010965704917012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945346069) (lf 8855401011470265925660) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548465) (lf 9150666037728258162766) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 945832893064839180) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 9076843001849941131286) (lf 2089087) (lf 2089087))) (node (node (lf 12282355881) (lf 9371783751342576058408) (lf 12282355881) (lf 12282355881)) (node (lf 6040436811) (lf 1157532865903755278) (lf 6040436811) (lf 6040436811)) (node (lf 1777873) (lf 738668406630416398) (lf 1777873) (lf 1777873)) (node (lf 3522863) (lf 137447141654554) (lf 3522863) (lf 3522863))) (node (node (lf 7583703057) (lf 9371783754641110941742) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 141302814277658) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826572574799) (lf 1125977980356378638) (lf 69826572574799) (lf 69826572574799)) (node (lf 878288799225069596) (lf 107759522054194) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 96217938911371) (lf 6862900449926877265948) (lf 1126035154961088622) (lf 96217938911371)) (node (lf 4094124085) (lf 8043735281518988918842) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 1157562556744679498) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440295513) (lf 1098960780235325462) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15944730714125) (lf 7600842271570151194654) (lf 15944730714125) (lf 15944730714125)) (node (lf 5167980613) (lf 1144031961553010774) (lf 5167980613) (lf 5167980613)) (node (lf 6241820701) (lf 891789696731136012) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 1044925280483049498) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1450153) (lf 8855220876281263800364) (lf 1450153) (lf 1450153)) (node (lf 51132458688581) (lf 17247387668) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781959) (lf 738668406630465550) (lf 16577781959) (lf 16577781959)) (node (lf 3375433) (lf 7748515306650433257508) (lf 3375433) (lf 3375433))) (node (node (lf 64325255864371) (lf 9150548926545760272430) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948557) (lf 891802890870751265) (lf 16174948557) (lf 16174948557)) (node (lf 62129722499121) (lf 115454224056340) (lf 62129722499121) (lf 62129722499121)) (node (lf 6715317483540607893520) (lf 1098989367538040882) (lf 6715317483540607893520) (lf 6715317483540607893520))))) (node (node (node (node (lf 1170973288927756300) (lf 8855220860888101011472) (lf 8707755023276515573828) (lf 1170973288927756300)) (node (lf 65424633258007) (lf 9150539922645040398388) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929188018558074372242) (lf 141300398063666) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 115454224252948) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 8043564128240474112028) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 9371873840927309676616) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 1126029660020228204) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 1107967979624480790) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431767) (lf 9371846796239801221150) (lf 52231030431767) (lf 52231030431767)) (node (lf 1035945575462789314) (lf 1157503178955145228) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 14967070927) (lf 909804095509250060) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 107759522054170) (lf 3440913) (lf 3440913))) (node (node (lf 90673421238059478307602444) (lf 9150503889449974857772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1157540563022135318) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835670185) (lf 882783596854001678) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490145) (lf 9076707901557701165092) (lf 3490145) (lf 3490145)))) (node (node (node (lf 3020038157) (lf 9150666003643397701648) (lf 9076861041537218084932) (lf 3020038157)) (node (lf 8120639529) (lf 7896125297933001785398) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 1157536168062566468) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975031351) (lf 909835981346619412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985504407) (lf 837755300919853084) (lf 100615985504407) (lf 100615985504407)) (node (lf 516153) (lf 9371927886321861476428) (lf 516153) (lf 516153)) (node (lf 67626341195851) (lf 8559928838321111941132) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084845) (lf 7748542320551616135190) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319071) (lf 9150666011339979096094) (lf 1319071) (lf 1319071)) (node (lf 15638012103) (lf 1157559254048997388) (lf 15638012103) (lf 15638012103)) (node (lf 729121) (lf 891789699415851020) (lf 729121) (lf 729121)) (node (lf 3408159) (lf 1108000964973576218) (lf 3408159) (lf 3408159))) (node (node (lf 7449600047) (lf 1144008871808827436) (lf 7449600047) (lf 7449600047)) (node (lf 61029271330831) (lf 107762944606234) (lf 61029271330831) (lf 61029271330831)) (node (lf 68177238007852) (lf 9224254820455253835790) (lf 68177238007852) (lf 68177238007852)) (node (lf 3375485) (lf 9224434976534976888868) (lf 3375485) (lf 3375485)))) (node (node (node (lf 918828891648401546) (lf 9371765728147973521432) (lf 1098987168515080262) (lf 918828891648401546)) (node (lf 4228341787) (lf 9150485882748046737466) (lf 4228341787) (lf 4228341787)) (node (lf 52232641470487) (lf 141300532625478) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310192311) (lf 127550731649044) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028833030774804) (lf 9371927859933582409756) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1515681) (lf 1144027563506499662) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675210) (lf 1107962482066096140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243663455) (lf 9076861016248450646038) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 15436464296) (lf 9371864816135868874792) (lf 15436464296) (lf 15436464296)) (node (lf 129207314784459) (lf 1157540562485264398) (lf 129207314784459) (lf 129207314784459)) (node (lf 1712289) (lf 909805195020632078) (lf 1712289) (lf 1712289)) (node (lf 3506487) (lf 882795691481907236) (lf 3506487) (lf 3506487))) (node (node (lf 16174686383) (lf 9371846805035894243374) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 10805428250) (lf 5436465169) (lf 5436465169)) (node (lf 69276749652046) (lf 882787994900283412) (lf 69276749652046) (lf 69276749652046)) (node (lf 954875284275494988) (lf 909835981346619442) (lf 954875284275494988) (lf 954875284275494988)))) (node (node (node (lf 783713206245908618) (lf 7822131141761518780444) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094074909) (lf 9371909862027747311674) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 115459526344786) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528305946681) (lf 7231862349700968775702) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237069837) (lf 6862999530218191224862) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 9372063002007264231514) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 1098955282677186572) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 1107975676205760538) (lf 1056895) (lf 1056895))) (node (node (lf 1908905) (lf 7527082324569524437036) (lf 1908905) (lf 1908905)) (node (lf 59928551710733) (lf 111061479538708) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 909805195020681230) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490121) (lf 9002893903664964468772) (lf 3490121) (lf 3490121))) (node (node (lf 64324987412501) (lf 9150566940944269787182) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 1157536165915082788) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856689) (lf 134148203429908) (lf 132507057856689) (lf 132507057856689)) (node (lf 8043483056850111528976) (lf 1062964968028782642) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 13490266265) (lf 7600896307069098344464) (lf 9224263857341322543172) (lf 13490266265)) (node (lf 12416639127) (lf 9150666023434607001652) (lf 12416639127) (lf 12416639127)) (node (lf 48933972369477) (lf 141302814277682) (lf 48933972369477) (lf 48933972369477)) (node (lf 68177573347380) (lf 134148203626516) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 46731190542357) (lf 8043591149838238384156) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 9371927884122838220872) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 141303753916526) (lf 14564368585) (lf 14564368585)) (node (lf 68177976049722) (lf 8707745990788493377558) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 86441664369572614550798350) (lf 9371864810638310735902) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729796874311) (lf 88520081489932) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587351) (lf 76973196328972) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 909835981346619418) (lf 3408153) (lf 3408153))) (node (node (lf 103915460010125) (lf 927836089560449068) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1157554856673509398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129196200) (lf 1044913185855258638) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3441009) (lf 945846089083928612) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217805837) (lf 9372062961325334003728) (lf 9224480030123436720196) (lf 42334217805837)) (node (lf 12416639129) (lf 9371900852629469298742) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 107762944950340) (lf 134704470319301) (lf 134704470319301)) (node (lf 69277219209270) (lf 1098987168514752532) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 118208171532435) (lf 8043699236229295472668) (lf 118208171532435) (lf 118208171532435)) (node (lf 1056825) (lf 1117004866096398412) (lf 1056825) (lf 1056825)) (node (lf 50033349713947) (lf 9224011624975863758860) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 9002920917566147346454) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1351717) (lf 1144001175227432990) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 88520215658510) (lf 15638012101) (lf 15638012101)) (node (lf 1827033) (lf 9076707888363561631756) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 1099005860212703258) (lf 3457321) (lf 3457321))) (node (node (lf 12819226767) (lf 7896026214343152943150) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 108862456250394) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873069) (lf 8707754993589701623822) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473789) (lf 9076897052742051069988) (lf 3473789) (lf 3473789)))) (node (node (node (lf 43432789811215) (lf 9371873814539030609944) (lf 9224480031222948347974) (lf 43432789811215)) (node (lf 67623924949019) (lf 8855355991966666555450) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907479) (lf 945866983227408458) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957968232630) (lf 738672804676976662) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 32437673631771) (lf 6862945487022662680606) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 9372026969911710318676) (lf 2105505) (lf 2105505)) (node (lf 1126020867820241098) (lf 7305586270103599759372) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 115457138711704186634747998) (lf 9076897045045469675542) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57727649128485) (lf 8855401018067335692328) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439435) (lf 1157559254183215118) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892547) (lf 1125977980355641358) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 1044925280483164196) (lf 3440955) (lf 3440955))) (node (node (lf 16174686377) (lf 7896134300734210031662) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 135250735710234) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1098960780235292692) (lf 1974385) (lf 1974385)) (node (lf 136352529088632) (lf 108859033698354) (lf 136352529088632) (lf 136352529088632)))) (node (node (node (lf 927837191354310794) (lf 9150296715071022415900) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107741) (lf 9371927876426256826426) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571222) (lf 1157560358258262098) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 8560027923010472411158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736230924) (lf 9371765731446508404766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561924366530) (lf 1144046255204171888) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832803997) (lf 7231862344203410636812) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 111055640870938) (lf 2105599) (lf 2105599))) (node (node (lf 3959808045) (lf 9371765739143089799212) (lf 3959808045) (lf 3959808045)) (node (lf 100344827939109294114897932) (lf 141303082745876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 65978214719560) (lf 1098956382188814350) (lf 65978214719560) (lf 65978214719560)) (node (lf 3490125) (lf 7748524313849688014884) (lf 3490125) (lf 3490125))) (node (node (lf 93091568025198314593222676) (lf 1080959576402952238) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5772050515) (lf 1157540563961659428) (lf 5772050515) (lf 5772050515)) (node (lf 1153054011328954544) (lf 882795691481792532) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 6862900443329807499280) (lf 1126015363751493682) (lf 6862900443329807499280) (lf 6862900443329807499280)))))) (node (node (node (node (node (lf 13020315786) (lf 6641602564839673528336) (lf 1126029657402867762) (lf 13020315786)) (node (lf 134153036562613) (lf 9371765743541136310324) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211795902611) (lf 141298250924068) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846348531) (lf 1062939679260966932) (lf 16846348531) (lf 16846348531))) (node (node (lf 10035389090458612408334) (lf 9371702679952213475356) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685058205) (lf 9372062984415078187066) (lf 12685058205) (lf 12685058205)) (node (lf 8120901719) (lf 1157560359734657128) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238713) (lf 891795194289471510) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 34636696870935) (lf 7896044219945569435678) (lf 34636696870935) (lf 34636696870935)) (node (lf 5235081287) (lf 141302814277665) (lf 5235081287) (lf 5235081287)) (node (lf 8523604059) (lf 8707601870102859120652) (lf 8523604059) (lf 8523604059)) (node (lf 3457285) (lf 134148203626522) (lf 3457285) (lf 3457285))) (node (node (lf 475182) (lf 837764097012875308) (lf 475182) (lf 475182)) (node (lf 112713566560397) (lf 137449758998548) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 7748371179367729233934) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359067) (lf 9076689887159191650340) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109962438312080) (lf 8043699229632225706000) (lf 9076707919149887209540) (lf 109962438312080)) (node (lf 1107989974287310998) (lf 7896044233139708969014) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158293) (lf 141303619682354) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004367540) (lf 945863679390810132) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 30238650343447) (lf 9371765730346996776988) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 8043708269816829296716) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1126035157578367094) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 7748524306153106620438) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 999903581619609742) (lf 8043735266125826129950) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12101532535098593321028) (lf 1157532865769537548) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 778333) (lf 9002893890470824935436) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 1098987168514752538) (lf 3375389) (lf 3375389))) (node (node (lf 1062952877965025444) (lf 8855419034664868462636) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028331806795) (lf 1125988427595989014) (lf 61028331806795) (lf 61028331806795)) (node (lf 137454793089226) (lf 1125977980355887118) (lf 137454793089226) (lf 137454793089226)) (node (lf 3375481) (lf 1044925280886259748) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112711552835723) (lf 9371648634557661675544) (lf 9224281872839343685702) (lf 112711552835723)) (node (lf 12416524441) (lf 9150666024534118629430) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 909835987185123398) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672215) (lf 111058056986644) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870386017198226) (lf 9371873816738053865500) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564833) (lf 9371909873022863589454) (lf 1564833) (lf 1564833)) (node (lf 121510733439179) (lf 882782497342128140) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 9076743922658138800150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11544101029) (lf 9371765736944066543656) (lf 11544101029) (lf 11544101029)) (node (lf 49483258363979) (lf 738678859104550926) (lf 49483258363979) (lf 49483258363979)) (node (lf 1810641) (lf 1107962482066833420) (lf 1810641) (lf 1810641)) (node (lf 3506477) (lf 1108015258624950298) (lf 3506477) (lf 3506477))) (node (node (lf 7583703085) (lf 8855274920576303972398) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728646) (lf 141301337702426) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1080994218401956012) (lf 9076842997451894620174) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3408255) (lf 945863679390810162) (lf 3408255) (lf 3408255)))) (node (node (node (lf 113809185431691) (lf 6346391615862070296604) (lf 9076861049233799479378) (lf 113809185431691)) (node (lf 137451705696443) (lf 8855364999165921312826) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441649815) (lf 141300801060938) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393833) (lf 1044917583901573142) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 49481915793435) (lf 774706005648179230) (lf 49481915793435) (lf 49481915793435)) (node (lf 1728707) (lf 1080981566635507798) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 738667307118837772) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889951) (lf 891802890870751258) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 12416524453) (lf 1144006672785571880) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478159274122) (lf 17247191060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 675618016813301774) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 1125990074983792676) (lf 3506497) (lf 3506497))) (node (node (lf 3892740147) (lf 9371873826633658515502) (lf 3892740147) (lf 3892740147)) (node (lf 16174948559) (lf 882795691481792545) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913457) (lf 107756703137812) (lf 62129856913457) (lf 62129856913457)) (node (lf 9371630615761105649680) (lf 1044946171204288562) (lf 9371630615761105649680) (lf 9371630615761105649680))))) (node (node (node (node (lf 303125) (lf 774698309066784784) (lf 7453376426261984362564) (lf 303125)) (node (lf 1499191) (lf 9371783757939645825076) (lf 1499191) (lf 1499191)) (node (lf 133605361344659) (lf 1157560355171254308) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 107756703334420) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 774704906136551452) (lf 14026940559) (lf 14026940559)) (node (lf 4228341807) (lf 9371864833728054919240) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 1157559260491448428) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 1062931982679687190) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52231030431771) (lf 837756400431480862) (lf 52231030431771) (lf 52231030431771)) (node (lf 127007486189767) (lf 134151224172660) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523604047) (lf 9224110704167666089996) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 945863679390810138) (lf 3383707) (lf 3383707))) (node (node (lf 7315234853) (lf 7896125292435443646508) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 1157515274254319638) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 9002749776382260445198) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408225) (lf 8707773020082839044132) (lf 3408225) (lf 3408225)))) (node (node (node (lf 111060205011083) (lf 9371873810140984098832) (lf 9076843027138708570180) (lf 111060205011083)) (node (lf 3825639449) (lf 837769594571014198) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 891820483057057825) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 1098986069003108372) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87421443301523) (lf 8043618171436002656284) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 9371900864724097204300) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 6051171644292049518604) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144052309766652090) (lf 9002902903167637831702) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 270365) (lf 9150566932148176764958) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 1157552656979132428) (lf 13490512069) (lf 13490512069)) (node (lf 761937) (lf 7748524300655548481548) (lf 761937) (lf 761937)) (node (lf 3490077) (lf 1062964968028782618) (lf 3490077) (lf 3490077))) (node (node (lf 8707709976289488437388) (lf 9372026947921477763116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271330891) (lf 10804936730) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722466349) (lf 8707745986390446866446) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473785) (lf 1062939679395774500) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112711552966797) (lf 7527046284777389129752) (lf 9076843028238220197958) (lf 112711552966797)) (node (lf 4094124083) (lf 1144014369366966326) (lf 4094124083) (lf 4094124083)) (node (lf 65426915254355) (lf 1062958374515998790) (lf 65426915254355) (lf 65426915254355)) (node (lf 135805995245751) (lf 1062964968028782612) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330428900450345598996) (lf 8855419025868775440412) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548449) (lf 1080977168588996686) (lf 1548449) (lf 1548449)) (node (lf 138003676356819) (lf 1062926485121302540) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 9224416954439885979670) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 15503581353) (lf 7600959370658021179432) (lf 15503581353) (lf 15503581353)) (node (lf 120410416455883) (lf 891801246435426318) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105561) (lf 78068681179150) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 1108019656671526938) (lf 3391797) (lf 3391797))) (node (node (lf 11879702701) (lf 7600959373956556062766) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 129753177489434) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574767) (lf 82465117093908) (lf 69826572574767) (lf 69826572574767)) (node (lf 878304192522305566) (lf 1098986069003108402) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 113810124955787) (lf 7379409283991684235292) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124077) (lf 9371900854828492554298) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 1157552661676752978) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 1107967979624284182) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537051025429) (lf 8043564129339985739806) (lf 33537051025429) (lf 33537051025429)) (node (lf 5704851525) (lf 1080983765658763354) (lf 5704851525) (lf 5704851525)) (node (lf 8389369933) (lf 945832893064888332) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118423230) (lf 1062939679260966938) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 15637815465) (lf 783720901484331052) (lf 15637815465) (lf 15637815465)) (node (lf 59928551710789) (lf 107762944606228) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023655) (lf 78068681228302) (lf 2023655) (lf 2023655)) (node (lf 3408201) (lf 8560172045895129923620) (lf 3408201) (lf 3408201))) (node (node (lf 64325524299827) (lf 963865986091106350) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 891802894830452772) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 127550328356884) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 6862891436130552741904) (lf 1107996566926999602) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 11342651537) (lf 9371729694952907980816) (lf 891820485741428804) (lf 11342651537)) (node (lf 11437512784544570728498) (lf 9150548929844295155764) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8929206032956583854226) (lf 141300532297778) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 127550328553492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14094090387) (lf 8855220867485170778140) (lf 14094090387) (lf 14094090387)) (node (lf 4228309023) (lf 8855401035659521736776) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 1157562559026380908) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 1125982378402398230) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86440483642843358226989070) (lf 8043699237328807100446) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1035945575865442498) (lf 88520081440780) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 17114587355) (lf 945832893065084940) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 1098986069003108378) (lf 3457297) (lf 3457297))) (node (node (lf 97318390243469) (lf 918828890305691692) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1044923634303172630) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465800) (lf 891790796242960398) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3514795) (lf 9224281854147646013476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 1080943083728535568) (lf 9224434994127162933316) (lf 24740957921293)) (node (lf 8120639513) (lf 9371864823832450269238) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 1157540566109143108) (lf 134704738771155) (lf 134704738771155)) (node (lf 69277286588502) (lf 945864778902454292) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 118208171548823) (lf 9371783744745506291740) (lf 118208171548823) (lf 118208171548823)) (node (lf 516145) (lf 9150666036628746534988) (lf 516145) (lf 516145)) (node (lf 52232909840411) (lf 8707502790911056789516) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084829) (lf 8560199059796312801302) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319069) (lf 1080950780309930014) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 1157560353560641548) (lf 128107132035269) (lf 128107132035269)) (node (lf 1056849) (lf 9002902897670079692812) (lf 1056849) (lf 1056849)) (node (lf 3490079) (lf 1126015363751493658) (lf 3490079) (lf 3490079))) (node (node (lf 7449468943) (lf 9150395804158429397038) (lf 7449468943) (lf 7449468943)) (node (lf 100948774286038799349235726) (lf 107760797122586) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61579966644268) (lf 7453376396575170412558) (lf 61579966644268) (lf 61579966644268)) (node (lf 3391869) (lf 1098968476817408036) (lf 3391869) (lf 3391869)))) (node (node (node (lf 918828892453732493) (lf 8043618169236979400728) (lf 1107994367904038982) (lf 918828892453732493)) (node (lf 8254906427) (lf 900822188377571386) (lf 8254906427) (lf 8254906427)) (node (lf 65426781003847) (lf 1157559257941311558) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805189939383) (lf 1108015258624950292) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416393367) (lf 9372026939125384740892) (lf 12416393367) (lf 12416393367)) (node (lf 2105529) (lf 9371927890719907987540) (lf 2105529) (lf 2105529)) (node (lf 999920078253867210) (lf 1125976880844013580) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 69827243663423) (lf 9224434968838395494422) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 15436529832) (lf 7896134297435675148328) (lf 15436529832) (lf 15436529832)) (node (lf 120410282221707) (lf 1157552657113350158) (lf 120410282221707) (lf 120410282221707)) (node (lf 9445732885817342951584) (lf 1044913185855012878) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522871) (lf 891802890870865956) (lf 3522871) (lf 3522871))) (node (node (lf 11879686313) (lf 7600977388355065577518) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 17247879194) (lf 5436448841) (lf 5436448841)) (node (lf 69276749652014) (lf 891795194289242132) (lf 69276749652014) (lf 69276749652014)) (node (lf 1144026468625399884) (lf 945864778902454322) (lf 1144026468625399884) (lf 1144026468625399884)))) (node (node (node (lf 927828394321764490) (lf 7895918118056491204636) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107765) (lf 8855419042361449857082) (lf 8389107765) (lf 8389107765)) (node (lf 135804116066455) (lf 115457378861138) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943320) (lf 7305649325995941199894) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569877) (lf 8043591150937750011934) (lf 51131384569877) (lf 51131384569877)) (node (lf 954875284611965122) (lf 1144034160576266330) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853197) (lf 1107962482066145292) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 1125990074983677978) (lf 1056893) (lf 1056893))) (node (node (lf 11879653541) (lf 7822230229749414133804) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 141300800765972) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 945833992576516110) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 9076680879959936892964) (lf 3539273) (lf 3539273))) (node (node (lf 33538661720085) (lf 981880384600621102) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 945846087204503585) (lf 1728595) (lf 1728595)) (node (lf 1153054011597586640) (lf 135247849275412) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 8855139796094808195088) (lf 115456103563314) (lf 8855139796094808195088) (lf 8855139796094808195088))))) (node (node (node (node (lf 11275534480) (lf 8043618164838932889616) (lf 7748542345840383574084) (lf 11275534480)) (node (lf 16577405111) (lf 9372026952319524274228) (lf 16577405111) (lf 16577405111)) (node (lf 64327403610195) (lf 141303082745906) (lf 64327403610195) (lf 64327403610195)) (node (lf 134706483601589) (lf 135247849472020) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801155093) (lf 9371756723147742019612) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 1080973870054113352) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 137449758998638) (lf 16711885013) (lf 16711885013)) (node (lf 69277487677498) (lf 882787997719232534) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 86441664369572614550765582) (lf 8043708244528061857822) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57730333745223) (lf 141296639623180) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967038111) (lf 1125976880844259340) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 945864778902454298) (lf 3424537) (lf 3424537))) (node (node (lf 130304812884133) (lf 9371873825534146887724) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 88520753266710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621220008) (lf 1062927584633176078) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457393) (lf 9002956954059747770404) (lf 3457393) (lf 3457393)))) (node (node (node (lf 95117487743115) (lf 1143993478646038544) (lf 7748542346939895201862) (lf 95117487743115)) (node (lf 16711622839) (lf 8855401025763917086774) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 141300398407748) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672243) (lf 1107994367903711252) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145171) (lf 8855355975473992138780) (lf 118209782145171) (lf 118209782145171)) (node (lf 96718788214909369626001440) (lf 9372062994310682837068) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694811) (lf 675616911396077580) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366109) (lf 9076707893861119770646) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3557138469) (lf 7379481348182792060968) (lf 3557138469) (lf 3557138469)) (node (lf 15638077641) (lf 141296773791758) (lf 15638077641) (lf 15638077641)) (node (lf 1827025) (lf 945832894944395276) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 1108013059601661978) (lf 3506473) (lf 3506473))) (node (node (lf 104465417232526) (lf 9150404811357684154414) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439695047) (lf 141300532297754) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307900154029) (lf 9076689875064563744782) (lf 130307900154029) (lf 130307900154029)) (node (lf 3506557) (lf 9224471005331995918372) (lf 3506557) (lf 3506557)))) (node (node (node (lf 43433863553039) (lf 9371927857734559154200) (lf 9076861044835752968266) (lf 43433863553039)) (node (lf 8254873627) (lf 9150503897146556252218) (lf 8254873627) (lf 8254873627)) (node (lf 65426780905495) (lf 1157540566511796298) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 82466727739414) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029859676187) (lf 8043537107742221467678) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 1144030862041382996) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126021967331868874) (lf 7748308127873434304524) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138711704186634747966) (lf 9224470997635414523926) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1333096279248805924) (lf 9150548923247225389096) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 8634058124478226456770) (lf 1157560353694859278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990891) (lf 675618011176157198) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 1062939679261081636) (lf 3375425) (lf 3375425))) (node (node (lf 16174686353) (lf 8043708253324154880046) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 141303753916442) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946281) (lf 1107967979624251412) (lf 62129856946281) (lf 62129856946281)) (node (lf 139651063988348) (lf 1098987168514752562) (lf 139651063988348) (lf 139651063988348)))) (node (node (node (lf 1187857) (lf 711654511353249820) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 9150666026733141884986) (lf 12685107381) (lf 12685107381)) (node (lf 9076770979996205891734) (lf 1157562557281550418) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955257345633878072) (lf 738672809643114518) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120958896832669) (lf 7379535385880762466334) (lf 120958896832669) (lf 120958896832669)) (node (lf 1630279) (lf 1144050653250683000) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 7305649320498383061004) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 115454224252954) (lf 2105593) (lf 2105593))) (node (node (lf 3892690988) (lf 7527109346167288709164) (lf 3892690988) (lf 3892690988)) (node (lf 114912724082885) (lf 7382245396) (lf 114912724082885) (lf 114912724082885)) (node (lf 65978214719528) (lf 1107963581577773070) (lf 65978214719528) (lf 65978214719528)) (node (lf 3359055) (lf 8560181053094384680996) (lf 3359055) (lf 3359055))) (node (node (lf 134702591025317) (lf 9372026949020989390894) (lf 134702591025317) (lf 134702591025317)) (node (lf 6040485971) (lf 1044925280483049505) (lf 6040485971) (lf 6040485971)) (node (lf 9445818463007429755056) (lf 891802890870751252) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 8043492064049366286352) (lf 1062977062656868402) (lf 8043492064049366286352) (lf 8043492064049366286352)))))))
set_option maxRecDepth 524288 in
private def p35858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450c4a38235039645a48a2867f0f521eac38187050f6e1e742f9852f07c21b2c40d827d009a451a8a2d167027a1c043a285c30b8a1bf437f8a4d0fa2154c2a782dd05ae121c245848f0926290451e8a3310aa101c17a80db08e2001c1a080472289459e8b486fd0e0229248a1894703961bfc5268235225216a437991670cfe14c42f9879d0e0a1cec0b151698dfa1bfc5268a4f05ae0b443078613040e281a8b3c6fd0e0229240e586ff149a08d489487af0e121cf40b151438e021d142e286ff05ae0b448a18605213e18928b1cc01001e2dea8a1c6fd22861c043a285c505ae0b448b19165a2ba281a8b1c6fd0dfe29343809129149e184c8b0cc8522b315ac2cb51438e021d142e185c50dfa1bfc5268a4f0fa20b5c16882c9228645842c685650c16439c503861322a645628b0c6fd0fa21d1438085c50b86450c89486ff149a293c16b8c850c26439c50351438dfe154c2a786050c46159417a858d21ba0d02894c7450dfa1bfc526870114921f442a9854f0ae615d45199129228618142e1862321ba0bd41a051438dfa1bfc5268a4f0e0229242bb894705ae1d142e290e7140e184c61381690dfa1bfc5268a4f140e184c8a18c0ca29f01640df51298dfa1c0452486ff149a15d45198745225217142e1914f072e0bd48afc6fd149e1bfc5268a3d0c22452a8a7c6fd0e02292437f8a4d0aee251c16b82d1229e45760a1820ca2a31c34392514f8dfa1bfc5268a4f140e184c63d854f0a92110c6208a3d084a2e0a894c7010e8a17148a7854f0a92111437e86ff149a1c045248577128e0b5c1689128a29f1c043a285c30b8a1bf452486ff149a15d45198577128e0b5c16882f5225318ac84fc14304051d1637f82d705a2157c3a2909f229d29166308c8b0dfa15242a084d518de12ec522474585ae0b448a88745170b183c1034a31970a199c5bd47459462454409e85a90dfa1c045248a4f0de6152401881a112fa071c13d81950e8a1c243de86cb09e644a44534a31a2a216842d1855f0ab216a437e86ff149a1c045248a4f0de6154c2a482dd05a2040c45384f304fa1b2c3db87030f36452c3118a31223a172c51b814307b2251c0e585770be545462af86fd0dfe29345278a070c4a184c8a8914a94631bf416482d104ca28c437f8a4d0e02292451985970aea456e60e825b191545661328a30a2af03848aac69717c5454e652825b184d454601885a90dfa1bfc52687011492293c379854f0a92453c09e81a112fa172c0e3827b032a0e5c3a284490e1228f43de861109d61b2a8a7c6fd0dfe293452782d705a208345038613181a2e0c0f88c26a28b1bf437f8a4d149e1c042a9854905b60b440d285c50b9615642af85a30b2e0e7417a8623147a18448a2514d96620634601514b9706002459a51498a920b741688102a28f040c4535145966a1bf416d82d1181a06940c6897ca28707c45c1514198b60eac650513f8cb6324a89ec471062d44ee0c48182a2731bf42908556a26f0a9409351358b221a3a137d13504e609bc4475135911209ec45a51338df2121c2818538862f0b8c18b5131a20e03f2897c2c90a82049a896c2d3058606fa895c5390dc21f0c3c65129850e449e09b80fea24b180c2b25123839e06aa890c49d088d443e17083e50a2a44648878557069e127417e45ff8e020fc42ff4b27964a2c9c16f511f8c0e089a88ec2f509f60e7288dc7010bfd446627a84f705f9445e3b082bea22b177c2ec510f87ca443c2ab511385c20bea87fd0ff057d4446300865aa21f0cac1e446618b4e159232ec65d0ab61982886c6070cb1442e3868798a2131c143d551078a721ca43dc878ea20b04dc27f9103809e04023cac70b0f2a14e2880c27b09de16c40ca837d0e8e1df63cb877ca1ff1d7c3e1c7c50f8543f61a784d6a1f73e8c25e8f96a1f31ee43a750f789461a3287ac3f7012d43ce2d085c8a1e3165434750ef8b42171a590cb2316420b7a876c1d7050a050c0d250eb8b4a0e6a608cc1118260b7a3a8c7ad0ea143a63038564a1cf050c1428204a1cb15ac2b250e38b421592870c70b0ecd437e1508262a1bb15c42b250db85c2159222ac45508a214e23acc7c50eb11b9637a86e4a1b31bdc27982bf01fa1d8486bc7b90e51435615f879f0f421d92869c6f70df616d2868c7b90f35433e38086fd15aa173c56750cd8aa60b7416d804d0125432e1d1834ca1871c0437f90c2a1930eb41a650c78c06188a862c2e706320c6c62190a505f5430e2bc857b15c9430604a8006a17f111c51e50ab8e0242aa85ec2e5070e0bf285dc2d705a2081a85cc0ed01cd42de2258400a16b07d45c050b38c26079a858c61707fd42be1968596a15b0e141c58c3f001a2cca855c3850b8542a613186aaa14f32741d58c58a14b102400350a386ea0d2a850c6ff05ae0b4484fc2030c4942760f981e6a13707d40f35099805201e284bc3690695425631a8a02a1130eac1a6496f8e0242244b7509386de0d2a848c013180d423e37f86fd08de1962846c25903d1422e014808b00f1422638085af0b6227f24b7c96f0b5625b2843c2d10592098a842c3ab0bb1420e2b090818052001a83fcbd718ce12f463c507d8756326a83dc19306ea264283cc5610abe41de2388418a0eb16bc2d88aeea0e70eac185507187ba072c2bc85f0a0df154c2a7830d0681) (ReplayFast.packedGroup 6 0x1e7604f809d113d1d1638086ff0dfa1bcc2a78549149e29245268a3b14660f742478575147a29143a2897d038e16b42f9879d0e0a1dc440dc81b064d1f4609e820c8e8b1bf4522870114921bfc5268a3b146615d43a28a4f05ae0b4447e8613140e1f4451b85ab1902083442ac7010dfe050c2cf481b85d211223e8c6fd0dfe29343e88855046e04c451d8a33091e1c0452483dd128e013c02688a71036073485f87150e2e1c14384871f0eca1e4c8b680d2928f1bf437f8a4d149e23f43098a070fa2215411b8701149228ec5198575091e0f743a285530a920b6c16883a1035e0ba409e8143064e251c3bb81cb02c6452e386874091fb1bf437f8a4d0fa2215411b8a450e02292451d8a330aea123c1ee8745149e1bcc2a98549191e19fc2d587af146e1c243b9832711fa0ba41d047d18dfa1c045248a4f148a1d148b48c8f0b5628dc8af8a3d0fa2153c2a482dd05ae111c06d8095000e011c8a5515f948a1bf43808a490dfe293451d8a330aea1d1452782d705a225f42d68c81191e184c503820d229305ec0a34a458dfa1c0452486ff149a28ec519857507ba293c379854905ba0b443078a4512fa071c2d6827b0be61e6c38187b70d9613cc8b84a45948a1bfc3808a3b0b2e156c312859f0e8a0b6c16891438286069a47ec0310dfa1c0452486ff149a28ec5198575091e0f7437982370cfe1eac38288fd02621c5445380491036073404448fd80621bf43808a490dfe293451d8a330aea123c52786f322ce23f42d5881b009a28da522c60f0dfa1c0452486ff149a28ec5198575091e1d1452785530a9232042d685ab12fa28dc52283a100620134027881b114e23f411a8231128e281c0a19162948b1bf43808a49149e1d1437f8a4d147628cc2ba8c810b5628dc2d6897d0c1e28f424782d705a210f48a18031070e01340278a451036229c30188fd0c4a08d484f8946a2871bf43808a490dfe293451d8a330aea293c3a28c810b5a25f416d82d1035528f637e8a3b0fa20bec37e8a4f0dfe293451e86110e02292451d8a330aea1d142a9854905ae0b448a48a37074200c48b7915f191e16b44be804d009e206c4539143046a08c48b28946a2df15242a987450dfa293c3808a49147628cc8a48a37074200c437f8a4d0aea0b5c1688c810b5a25f4026804f1036229c8a182350462251c84f8a06a2bf1c0437f86230ab6165a8a4c5ab05d630ea47ec6fd149e09f4279870114920f840e681330dfe293437982dd11f9450e37e8a4f04fa13cc3808a4907c2073409986ff149a1bcc16e8611091623f633f87a90f561c0c38287290e2a1e4407d80850a72043402c912f11f929062ef8c9a94771bf43808a490dfe29348a18577128e15cc3a28a4f0de645bc8ba801d0036215440d813109260f848af8a3709de16ac8a4803101121c4c38a87170e321c0c38287090e161de438f87930f460df41bd80d30a7217bc17483af147641bc520865d08ba324a8a4c6fd0e02292452785ab0e8a2cc401c9148a2bf1bf43808a490dfe29348a18577128e006c40d801d10aa45d48b787450aa615248b983a105ea45dc8af897d006e45268a488a6a2bf1bf43808a490dfe29342bb89470e8a0b6c16881af22be050c31551778dfa293c37f8a4d147a18443a2870114920b6c1688b31166a16b4315897d028606ba8b9c6fd0e0229241f086ff149a124c098854905ba0b4401880890e2a1c5c38287090e3e1d943c980d322da45c607f88a6a2db029437e8a4f0de6150416e82c909e609f429c82bf022a049447e51438e8a1bf437f8a4d0e02292452787d10aa6153c2a491710b5a16ac4be8a3722ee45cc8b6839b074200ac018804d009e206c4538133039a13cc13e90bf0e261c0c39480fb01fa450c22284871482101c00351778dfa1bfc8ba8a4ca2e71bf437f8a4d147a122c52786110de619fc3d787090e7a1eac38287150e0229248b885ab146e16b44be87450aa6152416d82d122de42fc1d081af067a04f464281630c56050c4a350bf8062013440d8133217d45c63a286fd0dfe29343808a49149e1bcc6408335067a45bc8b8879d0e0a1eac8ba9173147a1844245867ea2e71bf437f8a4d0e8a45d46408335067a1c04524916f22e21e74382873b187645cc2498855003a251c0098162a2eb08d411b8947003a21528b9c74519020cd419e86fd0e0229248b791710f3a1c143d586ff149a1bcc2a785490cfe183c22451718e8a1bf43808a490de6154c2a485410be60f641e983e1146e28ec40d83a101160f328b7c1cb039a251c00d881aa2db1d1437e87011492293c17a8a370b560cf464051438e8a1bf437f8a4d0e02292452786f30aa6153c2a482dd05a2112407f860f114e19fc8b380ed0f5616b42d5870512fa28dc38a83a1009a206c0e690bf87c202223a2c7450dfa1bfc52687010a9e15242e19143217e122c2478a3d14660bd4222516b8982317a894c1cd07c217ca881c2770d9542fe8a187010e8a170c2e286fd0a920b7416890bf2252440c4535129a25216a437e86ff149a1c045248a4f0de613cc13e86cb22ce1edc15d8235046e1c0c4a388550f3617cc00e83dd146542fe37e86ff149a293c2a785490c1e184485f516784fa13cc33f86cb228f1ea48a2c7b90f6d450e38087450b86171489485a90dfa1bfc5268a49149e1bcc2a482dd05a2)) (q (ReplayFast.packedGroup 6 0x1c043a989390dfe2bec0578861092600c457e87db0de6154c2a48541028e00fc02490cd11ae187c279827d232a15641e6836322e2135c8cc519585b60b248ca5199a20e2bc28cbd18f232602bc2a9854f05b60b241a0801f0ae2022c8cac1bf02a9458e0989162a32702bc012519188de089a8c7c2d705a205a410151118dfe1bf4888518b8dfe10f43028622948b1eb438f47538f3a1c0437e87db05ae0b243a98a45044e02ec0034a458592150416e8753044a04923a9c7450f3a1bf438087db0ea6001a3d3c8d709e6026c07e8a4501a11d8e3b182be8ea71bf437f870115f6150416e82c90ea618cc57480bd02491e7616e8029225d1d4e2a082dd0592049405286fd0dfe1c0457d80af10c208dc2498afd0de6152416e82d105921e7407f860f11ae19ec279827d0f4e1ea438787030ea61edc10d86c7051a462a3cec6fd0e022bf437f8afb0a9e152416e82d705a20254103844701fe287c56e879d0c262e0a8c6c3350b2d461e09880d50112460638f87ad0e2902be8be9181014a1c0437e8afd0dfe2bec37980af22fe02cc058893911ae2ba43a2865d090e18cc116829717be30a406e90b30cf6460e3d9821b0eaf1c343ab5181a2fa029401887010dfa1f6c16e82d10592001c014802b22fe44bc46b89392302461c3a280b915d214348c186fd0e022bf413e84f3025e1bcc16882c901f61c9c397870f0e161ccc3df811b0d8e0a448c5c6912313099c54151878dfa1c0457e827d09e604bc37985490a820a5c8c380fb0e4e1cbc387870b0e661efc08d86c70a121a4426d8af0a30f1bf438082d10592460a8c2c7c50ea5460e06e82631505460637e870115fa1bfc57d82d705a2183c3098207143d45fe2a482dd05a203fa8bec2dd05ae153c06d5107825e037c284910701f545ee38086fd0aa6152416e82db05a20e741ab802d06a62bc40498101225e2b4441c88d71272017406f8b44a2f31e5c3915177838617ca8bac02d000d45ce6268c610756320a07ec27d01f945c638086fd07b20f3c56851038c26440a55dc7010dfe188c2af85c492a71c0437e89530aea2aea4a9c7010dfa254c550516fa2ca1e328b6c53922d31c7c3d687908e131c2438b51658f8a1cca8b1c0d5148a03f28b0c20f0c79457e37f86fd0c02196422583fc957f1bfc37e8abea1f32e7460f82d70592089c64990d1842a1d1285fc6ff0dfa15b432d4abf88ee1962531cc5118e2115c64949998e021bf44cc8a6315f92aee2bd8964955f310c1b78c6a92a715dc4a94a8f8dfe1bf457f863315d9298e2d789b493b71c0416d82d1034a172a4ccc7010dfa16ac2d889ae8c3f187c4ed86fd0e022aec5608a630b5a281c4cc4a6393b6187c601800f16f9284619e82f892ab1c0437f856b02ea1662461c61f13b61c0437e8abb15820b4416d81af133216b48a647d78e1a1c6a3a1c10516ad187e3a18147161a1f5c46186ff0dfa2afc3808abb0e8625542bb82d10592187c5318a110ab242a2531cc1d0dfa0b441648c8b04ca096c5314a118e8644ec48ec1b102a9230e85d87d690531aac12681848faf05243a1c8c3006204f437e87d70dfe2afc560870115761bcc4148a8f07ba15d43a189990286284417c861322c2216e37f854f0a921894315860508891d0e0e385ad04f606542f990d10e8520a64618031027a1bf456087011576006c4148133039a0f8404487130e061d0c42d8a11028626642d6827b0329216e37e801d10b6006c41486ff157e2b0430986fd0a920b74168891d013642fa48ec6ff0dfa2afc2498231158209dc3808abb07c2073409988c3006204f4379854105ba0b240fe874f0e061c4c38e8761010a034415f8059014a0444094891c918704f437f86fd157e2b043808abb0a920b741688aaf0aea15dc5478955003620a48b1813322be050c50882770206230c118801d10b6124c04d80d503fa43e438e515f8dfa1bfc55f870115762abc2ba8a8f0aee255400d882913b62b042a482dd05a226642d68b31006e457a8b1c6fd0dfe2afc3808abb155e15d4547857712aa006c41489db1582152416e82d10c2628440a1899912fa457e08188c2955f2abc586c7010dfe15ac0b58598955f2cbc0048b7a9493121c33f461f8c0a31bc37e87d716f6187c17e8aaf084a30e24edc6ff0dfa2afc3808abb05a20b242e589db1492170c2ac85a121da16644aa82650aee456c5314a4993b61bf437f8abf1582284455a861314922ab60b4814894932cd40058c0c93b71c042e585a90dfa1bfc55f8ac115761bcc2a482dd05a200c40d08a4913b62ab45088277156a321458685750aee2a3c4aa801b105207341f080890e261c0c3db86cb09e642fe07f88c2956b1c0437f86250abe170a556c7010b960684526c2d705a2080a524c6ff0dfa2afc56082d705a2183c309820d1421291639487b90e39276e38085cb006216a437e8abb0de6154c2a082db059215cc2e185a10b4629144618049105204cc0e683e10be61e8c3858719010a01640df83cb13b6017c5564a458dfa2b0437985490a820b44164812f09e609f436587bf0e161cbc07d826709b6298c0708ab4947b1c243cf4a3b85ae0b4451bc60f041928ce16b82d10419281e16d82d1034d25f607581890b5a00dc02b8b30928f1c0437f8c85181a05ec2cf48fd8cfe0c9c3d788a78f421dca44fc1a10b89) (ReplayFast.packedGroup 6 0x1c0457e827d09e61bfc57d86f30a9e15242a082dd05ae0b24308848b016e049449c80df15e2136c26b869107ee1b1c3dd87050f0a10c404e81fc816f1bf437f870115f62bf404080a504fa13cc2a782dd05ae07f4245812f046e027405b470b834a171232bc2d105920992286c22d052a0afa1e8c2d7059215bc11340838102029438086fd0a820b7416b82c9024a24e40418af101be121c43080a70e8a0f445f185a5223e1aa21e8c6fd0e022bf416882c90d221a5c8c44117825e02de07c87290e061c7406a40838102029437e87010a9e0b7416b81fd022e1bf438082c90a82020405282dd024a24e42a785490152029c574874501060f4456e840309b211f42d2864f0d55020e37e8701022e02dc0418add07a302745b341178dfa1c0416485410102029416e812512720b4408480dd15060f4456e848710c2027408b869104cd121e04080a522f90f4637e87010592150404080a505ba049449c80dd150602dc2a782d706ef020c0fec0db10c1020e37e87010592150404080a505ba049449c87db0a9e02a40538ae90e8a100c23e86570105046613e84f30d8e451c33d41178dfa1c0457e827d09e604bc05786ff15f61bcc308848b0d8e1edc3dd87bf0e061c14385871d0f1e1e143978539086603f41bb88c3069e2b441ea83d110722a8400d801912ca218411a80d4816f0b4416485a504cd020e327856481031bf43808afd04fa13cc37f8afb0de60b5c16880810e061edc04180b70b52440c3658a37143d02de04180af0e021bf416d82d705a20b240d789af022e02dc0c78b20816f045c37e8701015e0b4416d8083035e02da08bc6fd0e02020c04087030f6e2bf413e84f30dfe2bec37991030d9628ec50f408381021c0c3db86fd0e022bf413e84f30dfe2bec37982d705a2020c2d491030d962e1450f40838106020438187830dfa1c0457e84f3015e1bfc57d85530a920b6c168811707420ba417a8add0c22122c219809d10c200740d58146822f187c05782db05a2046408b8b30823302bc38086fd05b60b4401e8118822f06ac4cc4083810605a408b4119835626ba08bc0af0e021bf437f8afb12a6167c59780ed1799020e09e80810e061d3c37e870115fa09f437f8afb0106287c08b860f2175045e37e870115fa020438186ff15f609f43a7813d0106287c08b88550286254c5bd41178dfa1c0457e827d01021c0c3db84f30de61b2c097872901fa02de0c989ae8107184c11881fc81031bf4380812f0dfe2bec38e808110c2124c11b80d28103153c16e82d701b61ea405786fd0dfe1c0457d86f3016e2ba424380811072046400b801912ca167c11a8b2f16f619f4076808281031bf437f870115f602dc5748081143e1dbc2868235022e2592286c6fd0e02020450f80b715d21d8409786fd0e022bf413e86f30f521dbc15f878f022e0b5c03f86fd0dfe1c0457d84870fb61bcc16880230a1a001c3d382070c1e19ea286c6fd0dfe1c0457d848715fa13cc09780af0de6154c2a087351272143414d853913fe0f6c1ea88c315a245ec0388353065e0f2239ac7010dfa150416e80b50e8a0a3414a8a8313fe01b489b411785ba1bf437f870115f6121c3c7871315fa13cc09786f3003a2a841ef8539010e143402c912f127102de37e87010ec22bf413e812f0dfe2bec37980b7017224e43a2822d052e0afc37e87010102287c39a812f015e1bfc57d855305ba0b6c3a9876f1072005c04981190b3e01645bd8b2f01da045a3b7c0af0e021bf40e481c512ca43b44d747538e021bf400c801d107207244b240818ec21cd438e86fd0e022bf413e812f015e1bfc57d86f30aa60b7416d82310ea621840408529090e123c5748aa122fa02dc05c89390e8a0a5c15f811f00b2024c3b788389633153c16e82d70166036a3b7c7010dfa072400e896481031bf438086ff15f61c743a9886104622bf430981eb0f521c4c09787db0de6153c16e82d70cf619fc3b780a101b62b743d380070102046441c90cd16320222866c0af0e021bf41ed83df11862a8417a917a963302bc38086fd05b60b440e289af155a069208cc0170032254a040c2dd05ae1bf438086ff15f61c743a988610a9e1dbc06d823115fa184c37987a90cf61d8439a827d025e02bc2a982db01da020c57480b7017224e43a28297022e0afc02c80811631020e3c787350dfa1c0457e84f3025e02bc37f8afb0de6154c16e82db0c661d1405a89390a1a14e408c805901062c6604988388f4f1bf437f870116322bea3b7c6fd0dfe1c0457d823115fa184c37987a90cf619fc38e875310c207ac3d3876f17052c6605980b115d218cc3a2476f8dfe18ac2a7862d0f1e1dbc37e870115fa13cc0978afb0de6150442d82e9087a2de458c82f51542254c00b883907be14e4191845305fe11e45744b198dfa1c043ed861f05f200e400c88388f4f02bc58c4753846204bc249809b01a102be37e870115fa1bfc57d8031015e21840988493046e433450f875322fe1e9a3a9c6fd0e022bf437f8afb219a287c3098753127202bc4308237092600c437982d7059202940538745044e18b433d87a90e061ca48b8917f11ad45c609884f3013603f28aac0df22a928c65188b82a19b1c0437f918f219a15ac2cc473d8f421cf2866d197231e464c05782d705a20cbc00f90bb0116080c8c5918f0dfa))) (q (q (ReplayFast.packedGroup 6 0x22438d87170ed61e843cc87210a721174069473981020f840e686fd0dfe2bfc249812f0f561ec43d687970e2a1c8c04480d50072027456082f515bd115637e86ff15fe19e44318493065e462c097860f01021bcc2a7854116f631bc33f809d0f561ec456f87ad0f2e0bd43c887231582034c1ec84f1014a115423d8aec8cf30cbc8c5812f0c1e1bf437f8aff01021bcc00c801d107e259c0e683e10aee31bc6268253190e19e430087ab0c461eb417a8715158200e404442538dfa153c2a0862d08ae11e457640b78dfa236c30786ff15fe020437981eb0462216c31582e904a6218c38f8aa505ea2ad405b471f87ba15d424788fc816f216c37f862b0dfa236c17a8019003a2b0441f81490072281c02b80b684a71bfc0f586250c02180c42d918b0c5609d437e8aff046204bc04086f30926026c5bd8b6d171215d455282f515822ad4278873916fa02942f580d10e461c7c3cb87ad0ece1cac15f80f904a61a6a394c2270e5121865bd8c39084a31ba42cc60521411ca63948a4e90ab18042b385648b1b16342b2483d8aa615041e54825831e30023bfc4f301fa1dfc365481788e2031205bc701016e187a3d4c169028d1e9e171832f05f11ca637e8a8f0e522bb23c1c60122be106c311477f8f7e1cbe3cb872e8ec318042b2473981021bf42a7854105ba0b5c164847d21f2036c11385ab0e8a2a3c57688630e5302ac5d24067a10e019a381c70311aa22dc07188808e071ea448880df14f914365eb85df17990ede5978bcd01da2dea033c54900ce0b8c37f8541076e143426c8605214a188a286c3b70a92019c17186ff0dfa150430186ab0b4a188c85284d6876f0edc37e86030d590ede2a482d105ba040437e855305b60b24286835914fa0edc049912f1046244406f8b4500b606fc38243b78dfa0d6453e854905a20b74080850d00ce153c2a082d705920edc5f18729178612ec5e3870301b604945c688591222029c0548745232229d2394c2e30dfe154c2a483c106c20d9c2ac855f0b460c4c311870f85ea0e821dbc0590dfa2a2413e84f314fa183c17f80810de6150416e82c901be244409287030e5231fc36384bd09661ed4636870f07821dfc53583d3076d1ca625f8b2d01da2de2381c2e3012a181483b43598e06097c1ac450d8dfa236c46a88b70d2e1c0c1acc2591859019e30786fd0a920b7416d82d1059204041ac802d00ce06ac131879b022e1ce43d387290e0a01b440b82d105b606ac16482630f36045c37e876114fa244428680df23162f343c187da8e530b4416482630a920b7408080810dfa1ca441e8a6b0ba22ccc4128bd6907b152416882dd02020b2413187290dfa020438180e115961744599882581da2e02394c6fd0102236c46388d5116e1744394473985a20b24131802d0f36045c02c86fd00de01c43828739102f236c44088d5116e1a5c3dbc0e317c5045e37e81168f371bf42a4854109b6135c2d0860b0d551ce616882c904c616a437e8739022e1d8239cc12f0dfa1bcc5448a7d122213cc13e86cb0a120a6c06f87c1023a1c3638687388ec31bf43d4870397c6096c5d8450d8dfa29f448880df17862f1c25d8be280cf0d6401680590a920b4416e81010c1e0b8c38086ff0dfa154c2a082c90ec215642af86230f3616a42e585a1073a447426d826723160c4c18a806700de01c438287030f6e14345958b1f165a05f425e8a7c8f6f1bf44da88e9135645544c4450d825e02040e186ff0dfa1bcc2a782dd05ae008406d80b90e8a1edc1f08037010e26d44d9871904fa438428647b781021bfc37e86f3107a20fc412822d0aea123c8b3479b805a0b8c2a98549073e187c218899900ce318c598831306e20cbc61d4761805a152416882dd02021bf42a9876f073e187c21889990ec2019c032889901021bf464685d1118d1dbe38085c486b3152416882dd02021c042a982db0592024c3b7802f08620d5c1a98359037e1edc2e2879a8f6f152416882dd0202020437e87b711b616b444847b785ba44bc2a982db0126020437e87b70b5a20fc5028ad5006e017c58a47b781021bf44cf897111d226ac2e880df17ad1e6e16d82c9037e154c16e80930dfa2cc45ac8c8d036e205c44c803712e110c6380861f0b962664218476197a22cc40768b7c8e07020437f86fd0de6236446d87fb112222dc440826f02660f840e685ad0522215444388610f6e1c0c3b0879b057e17cc11b8575108e007445d48618dfa236c37985490a821b2c36284e50d22136c46a48558aee08d441cd0d50be51f6e04086ff0dfa2a1c2bb894c8f53038406e89328f4f0b8c38086ff0ad21664189832d0f07154c2a4839d0f061e160a1885a8f070b6c16889db035d1dbe16d82d1059206940df87538ae21d3e0b481548e0b1bf438288988e6b097c0c247298d2e3282382c6fd140a27e48ab89cc890f03845f144318dfa0b6c1688b3103560f461e887fb007a20421e8c039007622421bbc2e3015f0cbc17d40818e021bf42a482dd05a202bc040810311ad07f61978020822f168435740b78b962664598409987a2054a040c6fd0e0202dc56e848710c22bf4279827d01021bfc57d8493046e026408b408397860dd458f40818106020405287010dfa153c2a4854105ba0b5c16481251272037406f8a8315e2136c3538376816f020c04080a50dfa) (ReplayFast.packedGroup 6 0x10ae00b80b70dfa1bfc57f80810de60b742a785490a820b24197833508922b7c24584550e462d746428c410aee10ac4b38539003a218c33b82370e72034a391c6fd0dfe2bfc05b854f0a92112456f871f85ae0b4438cc6150cf3081c511445597062dc451884230ada2de4214c609211d0f261c381298056014a07bc49307c20734099857501120c9c38d876b0eed005e37e86ff15fe020416e85530a9e152416880170ae615d42bb8aa512ce072c1a0801d0036218c41f8131046e124c1f083c90112461c38c871b0e2e1e5c3b587a10ece1e6439080d301ee03fc05b86fd05ae0b4446d809d01362b7c51182f5041a050c02b40f78dfa150416482dd014a04a449e86f30a920b4458a81030222044c46d82bf01ee14e21e4c6fd01021bfc57f80170aee259c0b4803101021bf437f8aff002e15d4552857712ce0074431804904eb02dc37e82d705a22e0c1068b6b144607cc5b64049816e1bf416e854905ae0b44081820d11b6026c51140178dfa1bfc57f801708aa005c0e583c9067a10a437e8049107e04cc13a87970e32021c04486790f4a1dac3a0879f0f421ebc37f8aff0de605844b3801d02f6218c249871f0cfd19e601880810dfa1bcc2a985490be217cc3b985a90cf230ca13ac6fd002e0f240e586ff15fe1cfc0ba8967046a0582024c01707920cf40e580b70dfa1bfc57f82dd0aa60b6c049801b003200c44b38863046a04c424987290eda2b7c39289b50092236c04e853101aa09d43918a230f2e28cc39f813d02c51c9637e8ac1016e020438081890b5e172c6478c3b0e4a2df23b6c0b70a9e152422447298dfa1bfc57f8493006202dc2a78549009a012c4da88db04f21db4298c09d09da458a214c0b70dfa1bfc57f808105ba154c2a7854905b614c429783e107b220fc560809300360064026804b0062259c43189b511b608d413c9163013a1db21e4c0170396020437e86f305ba154c2a7854105b62d5c1a08c4d0ee610a42f883e107a60f6441f8ad51582024c1c383c88853005c05b8c8503961bf437f8aff05ae0b443cf87a50f421dac3a0842910c600744b3823502c604f4216cb7b041a07e451144298e421ebc5838c4d0dfa1bfc57f86f30a9e150411b84930cfa034c316845f014a1ca20e5c0810dfa072c0e68967003620fa00bc0b70dfa1bfc57f80810de62a941ee848f0852218c2168c8516ae31345bd8725064e1dd43cb87a30ee617c483881cd12ce005c41f47738dfa154c2a083b30ee51c9605b86fd0a9e1524174842f0ed910b637f870122b110a621680a50dfa1bfc57f8aa5091e02041ee87010de604c411b80d30e461c943cb876b0f621ddc33f832705d210a42cf817b0e3f02dc37e86ff15fe153c2a482d705a208342248a230c2a2b7a214c6fd0dfe2bfc3798237154a123c21680a50262034c04083dd0e4a1dac3cc82dd0a820b2421485390e3e049c49e471f96ae04345e6442981021bf455283dd0dfe2bfc24780a5026208dc06987250ed61ddc19382e90de61c8c3cb87b10cfe02dc2a7854908521db2216c6fd154a02dc16e8541059204a449e917d10c61c7c6428b57085a2e6238fc6fd22fa218c55287010dfe167c0bd88610dfa1bfc57f8237016e0204379854f0a920b5c168820d14461eac38f8b8305d2027c3b648618dfa45f4431854105920b74094893d154a02dc4a38b8f085a2d223d5c6fd0a820b2416e8129127a07e45b18b3f085b044c2164773879a2b52216c12d0dfa1bfc57f848f010215d41ee80b70de6153c2a48541046e02a457684810c5a19f43d587af0f621eb43d087970f221dcc3918539064e035421682e90edb112456f47498f2e1c623a1c1cd07c2021239cc129022624f205bc955016d1ca62408aec8cef1bf443187df05ba153c2a482d101fe236c04e8adf088a025423880070f3a031222ec6010cb10a6e37e82d705921ca205bc2d10a920b7407f80b684a731345cc845918dd02de12986fd016e288c46d812f0dfe2bfc3ef80810aa6153c33b8237092611742ba8577154a259c1a0801b00ce20fc01881cd07c2022438887170f8a1e843a4872101a61ce4003879d127a02a40538aed149e41bc0a68ad5140a017414d85d103711ce616b82d10002427c028445d8dfa1bfc57f8677092608dc12988db025e183c3ef86f305ba15041648b7b08ba19fc04e87b115be1e5c39180d3014a1ce43a18007081204945e68af701be24f23a1c6fd0f3a00a449e874317991ce637e8733876e236a33cc37907422b0233bc2530dfa236c097860f0dfe2bfc04086f305ba154c2a782d710c6036c33b834100320074033883f12ce00c40e683e10aee08d4044845d0e3211c43cb8aed0f62292233bc6fd04a61bfc57f8081154a15d4278cb7b002230e222ec6fd0a9e1524222886115bd094e37e88db025e183c37f8aff01021bcc16e854f05ae0ba48c58253154a0f742ba848f16f631bc38f8327056a0aec1168235046e1db43ba8771149e259c43187c50f2e1eb400b80db0e661ec438a883f014a02e405a867701122bb449e80ed08a6046a129c6fd11b61bf437f8aff04a6115611a823712ce00744314253865e462c30786fd0dfe2bfc04086f30a9e150433c8863092611542bb8967003620fc0e683e10e7219ec316847915da117456082f515be02745bc825316e5117609784f10072)) (q (ReplayFast.packedGroup 6 0x23b40db83b110c6279c4f289df0f6f1a543db403d807a236401688998aa6150444c48d9807a235c2ad85590e021bf416e85530a920b6c16882c916a600ac1a9835d01262c540808b450b861aa40d58b5916c2099c218819304be2534349898691af154c2a08343113315c41e347af86d20d2201ec55b0ab21c0437e803d0f5e00a40168b2b11ae171463181931131235e2ad85590dfa062444cc829005a319c5e1854905a20b7401481010dfa1504164826709b631b4413806d11b1209e5e18c6d04be15242a084db11ae209a443c9c50d26272a413c6fd01021c142e88a6a8f5f00f42ad85590e021bf416e85530a920b6c16882c9037e2d6c5a9802b01262c5408088270b8a2d640c9888711321aa41ab84310f5e264a44ccb450dfa0b441648b6104ce097c4b489890ba62602443c7010dfa0f444b785d30b9e266a413c2d100562c542ac870105b606ac2e18385001a2d3201ec55b0ab21bf449c8899005200f435484a9104e0d2a430cb3303263232413c5590e02171414d834d0ae20eac594837518a10a6e5998375191900f62a482d105ba00a408085590e0217142a98343073e1504164826709b600f430f882711fa218424385d300ca01b414d48618ab21c042e28553068615241cf861f10c2221a413c61f0e022ac452d8aa70b9a23b201ec3430a92150426d82d105ba040438086fd128e254c12f84c114ca29dc4578a7d1306173401e8b3285370d0c2a482d105ba040414d8553073e1504164826709b625944b3898d104e1a4c34c8a60904f1c0455888bd156625f4413498d92fe1a644c84967868615242a084db0aa60e7c59d8be3192e41ec0c9897f01c6238a4b2c3430a92150426d82d105ba04042a9839f0e02251c0c1895304be130453b88af14f625f440f495381062f424a6c9830d2a26a24a3cb3b06ea325a44cc5590ab61bf416882c92152226249cc55b0ab21bf416882c9215224e40148899968a0d0c2a4854105a20b2413384db16c2226412f84c114c924e60c4855b0ab21bf4414818911b6152416882c904ce0b7408087010ab20b6c0d585c306d224961a185490a82136c1a5834911fa121e24389218ba6174404044878e021c142e689c7112e1a6424348fd97ae130465048ed97ae097c65048db8362060a46cc70311af15bc461c6cf18d522665ad83ab0ae22d42443cb3b0ab21c042a985490b8a0e7c64b83750fbd218e38086fd124a24842e788ec90c31a4c555482d95662ac42d689908fbf187c3808aa90f5f17344c685ad15551e763ce870113c22484567805b105a010401f8aa90b62266a3d5c5590e021e7e1cb85c28ee7273c54a85cf15211db6097809d046603523a0c1d901251ce628b86f08e67147423c4729937e42544f647258bae15dc31c471f87d613dc2ab45f18df617c238dc3f301251c660e185ee820704dc081471783b206aa385c27d0d91027e05c823d013d19e629d853f073d10b624b851b07ca155a1e7c2eb07ae0df20e5c12d079e018429c916f023d03fe0f981f91c2102de11b84930a7245a406840a180560d8204fc49b01b5023604681770045005e37e82dd0a920b4400b80ff11b5012630386aa802f005c05b86fd0a9e152416b82d108922b7c02480a10cf1012637e80b70a9e005c2a4844915be1bfc57f82d705a21c645c14017802e1bf43ef87010dfe154c2a482db05a2012404f8029005a072a14dc5530a920b6c16881ab073e10c20e5c33d0b3e0be42cb817b073e1564385409f8dfa1f7c0038049067a012405b86fd0fbe1c0437f82dd0a9e152416b82fb0b2e111c2b38407012a0a6c06d88628093005c02c80b70dfa1bfc57f808105ae0b440248adf091610b42ba8577154a259c00d801d039620fc431813307c2021c11b87170f421c8406a809f0cf110b637e804915be1bfc57f80b70e3e3212024c04916f602dc64286fd05ae0b4421640498092005c02c80b70dfa1bfc57f87df0102153c2a485750aee2a944b382f50036072c5608007107e0f6409980870e361dac3cc8447080e10245768af709c644ca024c01700b21bf437f8aff01020b742a482d10052040446d812f0e4a15d42bb8aa512ce006c0e5801d107e218c1f082370926021c38b87a10e42035404e809b00922b7c51182f5028610c2392c6fd0a92005c01482d105ba040439947238f36045a216c207183a07d451144298e021bfc2b490ae876f15b42144275834a0e742e54017802e1c8c19a8723076e005c05b86fd0dfe2bfc040854f0a920b5c168820d085a288c2bb8967065e007413a844910c6027c56f4723876e1bf437f8aff01022a942ba8723085b02dc6428c010dfa0b5c168842c8e471bfc00b87010e4919de5ae8b570cce2d7a215c23502c50ede09e8017016e1bf437f8aff0fbe020416e855305b60b5c16883b7107e024c2158aa50aea251c33b87228e4b15a42cb467785f2013422ac207029510ae05b86fd0dfe2bfc040832f066a006c39189670aee32121dbc017016e1bf437f8aff01020b742a7854905a210ac08188db076e0cbc19a84490e462b7c6428b83166a02842bb80371446259c0a189b4876f1bf4168854905ba10ac08188db010201fc37f8aff154a008c2ba817b076d10ae04083e1039a04cc00b82ff0dfa1bfc57f803101121c6c38b876b0f421e643bb872108562a942ba848f0649) (q (ReplayFast.packedGroup 6 0xec41d98c489393115c63f48d998aa115c63c474d8dfe1d3486188d893830eb463348cd81da115c2ef88cc92a31d3454c857712a126fe4df916b178d26fe25f84bb1785258e37f86fd01022bd42bb8962937b15242a084da90c321841ae874510c21a5452149bb8e020204577869514ed26d6254840093671ad434e49af980e002c59947738e021bf43b948c38dfa230c1ae8a750d2629ca4ccc4bf0d3d2636367869e93032f34630895d89820d32461c6fd118629c24a1c4bf08011b4e38086ff0da5235e46b895d18b1235e4a188d692fb112c4b3865c92db2b4c4f185cf159923b638086fd11da27724b5c7010dfe2b943188a3e92bb312c22d8b929287115c22f8b948e9b1c043a641b98dfa156c2ac81b911fb421c35548d798fa11645d2474d92ba430c54b474b8aea275238cc5770af2274a369c9fb128615ec4e8435382d206920dcc359030e15bc4be83590ae223f416882c904ce0d4c0dc87190da625b40a887db0d9e07a461447198ae6156438086ff0dfa154c2a78c590d9e020454385df0aea25ac62846d392d224842b9803d0ab21c042a9854f0a92150436986cf0b9e2a043498a7709b243141a783f714a6170c1a08c9305d21ad446b46d38ae6156437f86fd0aa6153c0408a870bbe15d452c83412156324c319830283730d646128967184a15c462a856f193a2c2c0d8835912fa23f42b982d10592099c1a985590aa6153c16d82d702a626343698981038606e43a6874b0ed61e843d287650e320d048558169191a301c10181a71702063c0f889728e33070c36986ff0de626641088631057e2a1452a86bd063a1c624ccca2d0aea2892492cc9d0a9e15042408924931b32742ad86ff0dfa153c2a08a870e8a199c3198c9b14ea224c311840708f125f647e8353194215c42b78ca905a20b241338359185a25f44c085cf030d260638086ff14fe18c40f4497d8ae6156438086ff0dfa154c2a78081150e177c2ba8c9712d729644b585c292db1c043a285cf145525ae1c2834092d3248438086fd14ce173c53548fd85a20b24133856b0ae215bc6458bcd04be307447e8967841e07a247ec6fd0dfe321c64186cf150e00f42ae854f0a821d1447e863314ea430423c49658e021bfc37e89c3139a27244e389bb0c62173464e495f88ae10024adc9c70d2a27f24acc6fd13ce27944a9c6930699253e4ac895b0aea253a2edc6cf0bb51ca637f86fd0e5124e638086ff13c627842ba89ce924b31545d08c2508be096c10a8a2691fb320c5cc8c1d0d9e4342476cac70b9e2b0a394c72911da18c431789bc91db1bf437f87290e8a18cc4f848d98aea257a46bcca318fa462c62148c395c21a5457148998c6a1a7a449c03d0aba001a443c7af0b8521863a28a290d2628ba1aec6990d2e005a1a9c35d06a5143640a8acb0d2a2b221a9c5490a82136c16882c904ce14346368bc304be15ac6308861110e0d4a430cc67029e15bc46187da8a1b156438084310ae22184286818690c732341d58c508a1b23b412f8bd1177e0eac2ec856b0a1921862ac870110c210c464b48618ae232848a085d90bbe15ac64547b784be061a218d13b0b890d760d882d10592099c2ac870108620d742e185c506d2441449244318a92150426d8c6d1786319c12f886286bb15242a084db05a20b24133843106ba1edc43088639242226440a48618e02323447e898314ee16b453d483d8aba0be240ac6fd14ca29ac3498a688f6f1c04476817d04be2f442b58571113214345df83ab133510c60c4835903090d7616882c904ce1c046508c970ad615c444c8c8b2282177c1ac8a668203187c530869314b5010e1b78bb8807b156c2ac87010dfa0b742a985490a820b6c16882c9007a01640df80430d561aa489b87b700560d741ab80930202170c0d58431102a1c042ac86fd0ab6010c35487b706ae170c01586ab049a21840c247b780861bf42ad85590d56093401e88d718ce121e0db818686a71bf400b89f90d2e2732021c03d00b2156438085530a82010c2e28353090e15c41e644878a920b4416e802b0202016416d855301260b24133912f037e1c043db8357107a06dc2438705104e204c44989c311b200dc59d483d8a920b4416e810117ae23b4430888911c2037c4c147b78a920b4416e810100b20b6c2a980930592099c89781bf0e0210c43db8815836e209c40a89e113ca204c4be8892902b173440a805d11e1209e4b685cd12d51ede2a482d105ba04044768b3310c225fc444803910110d4e2ac87010086171416882c904ce0b6c01e8059037e235c5e1883d18ce31b40178c63036e209c12f896f008a2702021c03d00b2156438082db05a2010c41e802b06a624e2021c95305a20b2413382dd007a016489782db037e1524021802b020225943828967090e218c4f289df0f6e270a4b3cca111da221a243c7050e02121c2e689f292cb062401e81b711da0612021c2d10592099c16d803d00b206fc46b8c67005e010c41349538ab21c042a4854105b60b4426d8357005624e62e181aa91b305f434a89e491af00f446b855b0ab21bf403086a909520d341d883ad0ae23152030c2db00b20b240df83430a921504168826709b6236403089c314ca06dc47e4061868615242a084db05ba016489783b111fa242403089c491b30d0c2a4854109b60b7402c912f0dfa) (ReplayFast.packedGroup 6 0x2d8e31382f88f030ff420d8781205a109472a4b4982ba1d4e3a98b3f83121ea23a9c8db0ea52cd620d83fc962b404c7908afd86de12f41a54afb83fe059c0a44add83ea0792219c349069a0dcc1b584af0ed10e561ca82fc82bb2b740ae84331f06115c1fe8e09083610947b98781a226189e18c8308886705742b8843315263bc2219c44b062e0e8c1a684bd1de107861fe81e5083607ac313415d8d22063c8698185030609340d8828f0f022bec54984330ab2156c3e2820f02a6056c0a081e118420572219c159041e18f431d86670cda004c00783fd0866100257dc4571fba096479247818ae205640aa820f02b60504009800f04da2bec31e863b07fa1004333866d086712bc25584330dc61f0c3c04afb8896113c2298315062e0c641d185830b020d3433785eb0bd212ac5bf876895bb2b747d3475b8c76083c0ab815b0b0615fc18c85af0eba0c4a3accf550a5700446fd42618c7a18ec37a82930cde09843ac875b0ebe1f1c29586e295ef3da40088dfe95e31b348b04aed841e0562574ca93069a112c571c3a3062d2b8625e8adfa1960c4a56ec00f1ca92b561b78e2895a3109c1fe4acb86322b261d18312958f180c3584ac586d2106c17b4ac18022381255fc15b12392ad6170800695670b848924aab84b22a62553c5eb031616da552c7950f912a8633384270c352a660f3818503d62a5e0c4814a952b199c30c85ab0af91d761d183488ea30c1414ac349063208a61b482f88147028c0f241fb86ea0d220aec295045209b40fd82610cce1d643af815d038615fa0fdc26d04c21d743a8800f03f52a4e25e8400951f0eb4185496b947a1e3a3e2c63d08021b3425486b28f7312a4358412f825e44c208cc6f7023102de09880b68eff04bc3bf47ad8dee459a3d0c4e7220d1e6609790d88a631234298476d891a1db2274c96b01010f3e27483ce8e171bdc38547978df2440a3c9c6fb22ed03f609780fc8f231bfc89a476b8dfe43c233fc6f90cfd19f637c867c81f704bc07d40f9825e03e2370c6f50dc11b8e37a86e28dbb1bd436e46df8dea1b7a33dc6f90cf51b1637b86c4811304cc0444085826602122f9c6fb0be5035609880d481a304c406840cf8262033a069c13101a51b1e37b86c68d971bdc36546c38dee1b0a364c6f70d9117be37d85ee8e631dac39847758f2e1dd239bc7970e6d00563d080148ef71e843bd47718f5a1dc23bcc7b90ef11d6e3dc875a8f0f1f143c345398f3214e23c7c7930a711e363c885388ecf1e3c29c47658f1a14e215fc767057d1c1e3b282be802b1c1c00a4a8985c2420208dc12d02350476096811c810f04cc043411f825a047a39cc6fd0e712a0e37f90f68e8304ec3a0471b82761c6a050c2e501411d0e099874294eb1bec8944a6b807a2afa533c2e1223129561f5911c94a709048734a4f9242433a17cc2e105f1024e09d809286c70b941b14125826a04922fec7010bf917ee38085fa8bf31c042fc45f78e0217da17ec2e105f91056173841488270b9c209441185ce104217bc2e105ed0c56171831486230b8c188431385c60c4a20bc2e7082d1066173841886bf0b941af436785ca0d9a06dc13901b50d86172836086cb0b941b2468f8dfe1a3a378c6fd0de11a3637f868c8d171bfc34546898dfe1a22524c09520f1048e09a8122824f04d409346ef8dfa1bba376c6fd0dd928461708a10813f04e404f4a43807a444239dc7ad0e751da615f853922161da251fcf591477003c7094a39801e386251bcf5b1467003c70a4a31831e060a516c319060d1d7e3af82be94570afc3b58768944f00a40458054944b022c03b489983d222642004a23811601d250fc45706152816302856493ff31ac22b8c5e93e70ecc18549f188b20c2a4f6c00b180d277e04a822693bb12f41a649db8c1615924e9c6ff0dfa020456985751529272638c83ab16a520560098c3e80931bf4024450d902a0d74286495781021c044ab49658d6a3212286c6fd0a19255e5338695159d253e62a8c59189a316c47689418d9e0202492c1f51711224e0f581e685bb185c57541b984ba426a0a8c1f30281026622f830a807b15c416882c9128209942a08553037201641e6809902a2053c2b782dd007a15741ac896512d2328486089248133224c16d82c9037201640df809905b925062ad855911fb1bf447e48ed98aa177c6284099812a026246bc6670c7515ee380894f11ae15ec2bb8a9091af1c0437f8acd0af22a4a3d5c6fd09a61aa216ec57105b91ca638086ff1282278c2bb89e085bb06e402c803d0aba156416e85530a9e150416d82c90ad615bc1e68479037e23b449f88d7138206dc3d5871907660d8c62c872902a21b4c1a089c9070e024a3d5c1b90ade23b44e081b70ad624fc16d82c900b206fc2a08553079a156438086ff0a9e0b444f089e31272177c2bb834114c625040b485c50f560692476c5410a9215642ae8553037201641e6803d0a9e15bc23c82db059206fc476871906ce1bf42ad90870d561362476c56f0ad61c0437f86fd15862b1c56288ed193a320c3188577147205444ab49cf8c6a07a24e4c8930162007a4e0c8d919391b4e37f86d2929f1c0437f894e928b316c4e48ca8927f3134643845718dd1c664e789c118a91b4e3698719128a15d449f49518e0227842d689e48e9b1bfc3a68950939f))))) (q (q (q (ReplayFast.packedGroup 6 0x44c47ab519b99fa42046c151999dca39d48988f54a32f06c40c351958c16105c20a84610955464e255855708d204ba8c8c00f1c59463e0c78185001e462670d82591be545ee35886ab055a1ce28bbc175004945be11f868aa2d7383c12c8de6a2cf03948b38f9ca2d33db40088e02a2cf003c7285163875a0a52114c571045145860099159801e389a8abc20f0c714556197831307460d241b482f6852b0a541835147882e0bdc25490969d0337447408e5d1ce644de12c909aa26b08540f4513388960c22898c2152119447e21e9112a20b10e417e439588720e52870c3ad21920c2c86cc4a9089604ba453c327114e1e3a56ac31905f112ae26484cf0aad08a6197822882bb10f417e412f8c161062072c12f15aa057486c834b07fa108c20e84ab20f60eac1d1801101ca43842b58dff22070cd418950e1a0f60e9c1d783ab0d22440c5f68bef1efe1d9c2ef914521c1440e83d83a30ae20c4c18c8c0b15812b56097801101ca3822097c12f01ca4364881834907460eac7b4857106260c646058ad4a20704bc0728f72a1b30574549812f06de0394772475b8ae20bfc1b78c09095e1d6c229c66d06450576072844b08ae057486c857108a541de0f581e488a71d7418b415d88a6113c22b844b025e03941b78beb17ce3da42b8831502ba0c8c56ac3351edd0576072812f08ae0dbc7b4857108960c5419a815c825f41dc0978ad517270eac1a44ad5a2062a4c0728b9315aa3b9a881d07701ca2e4c56a845721b141de5ca836901ca2e4c56a845705fa3b9c20d91029c53165c1f385fa97270394174812f172638a483b8a9306920eac773507781ca0ba40978b93172a38a622b844f08a63dfc5f68bef064643625c9cb931c51302e2ef90d5157e16025c9cb93172930260c18185036209340ac820f0c7a1b342e9912f06992e4e2b8844b062e0e8c5c98348977707ac3154b938ae2112c18a8319062e0e8c09780e5172616bc2ec85d502fa18d431781e90afa3d725c9c57108960c5418c8317074615c40c1834d036212f40aa8eed15e3056c894414f9f5230246058322825f03940ae812f03262b548828f831a122dc46c68175067a053a56ac56b065a427c189826d889641da097c12f02ba15ac88281cb8696060c0c284a9036209340ac8af10d5905064da86ac825f0574072844b08ae427c7c140e5831e447c0c18185049a1744072836f025e0504225845722223c3412c8fc2825f063c0c185d106de03940c2824d025e05060a0800f20e6388a0a0c1b10ae205641079130825f063c0c185d106de06c486984af0896115c227812f185e42ec809412f8ae20c540aa831902b644a40078ad481cb063c0c185d106d228440c781830ba20da45c9818f0306061412685d106d203942ac855b05fa106c3dc83fe81cb063c0c28183036205540ad814104da116c22784570016003c126913305d206d486984af06e60dac0978bbb097a03940e5834c97773c845dd8322a26706c42b88159041e429422591318c7a1004366912f89521ab2894c5df0b01447e0c7815d030606c488ec56b02ea055288cc013221544462b590f8a217003c7114c99842a3262883c33d222544160ae836917260da42258457213e0bf420d8f25220712f41ff50f9866a0c5287bcf7321e3004470450e786320bca870c5b70b66064436350d9869612f477350d58bbe175c1a581870d9a4346254824d0d59433e20d8376a19b0ca418950cb8ad20cb418946af8bae1b34356c6af0abe1ab2862c32d04530c4c1d182290691430e0db8182a183115c1d58295215512be25783af0699427e2b4909e8647177c85d90c1031606441b98322a18306d436d85d6a177177c0c281830b6a16dc14781b309de09cc191c36b0ed21e3c33788a7064615f2857c319060942ae1d583048ba30d242e885b6a1530da43d350a5865e0c52850c737057d427e1968314a12b189c847cb35222541ee1b78348a0ef0e8c83b5079a2260be424a84fb0aad41de1a48369166a0bda64cc1f303c92e3e0088de28f03064c1ba907909520d2a3a8ceed0af3003c6f741e186360c220b2c63b0c6e1bd414c8aa50dc5053e0458022824305743c08b8f20e23c9422b8751075a0e8c1d48d7b20ee0d2c25484ab02423d242bc86670ab2156c64c41219e4a115c5eb8bd507ee1a443018afb03c2156483c81890326052c0a38cf3040205940a7802915120b7c03e8121012d41de1b4834505fa106c1fd4c998c6e1b343544579967e16dc64c85750af241da83cc185049a1ac283bc2e10b060c6459a82faa0e312f4837c34b07fe39561b4841b05f92e3e2b88b8f1caa2a4c78a80111be5078659f81e09cab112c18b83a3069a0d2425e836f1e29326655390d3030606142db85b903620a3c2f4827302aa056c2c186670cda19bc64c8768971f2e3c5ca8e298ae22f4e1a48bb987460986197831283c32a9c0c1818503620564107863b0cca07842dc827304c12e561b48b93966a0bf25c7c5710896113c18a831706320e8c1a48b7921a6060c0c281b1051e05540ad85830b0219bc2f5834d097a2f4c219824f1e092de60c48b79171b056c0a34b83841e2dfe0ad815696f30da42d782f90632160254ac36905fa0be420d831915292dce333861a8f032d2482684570f012dc61d6834896db2ab40b4820102aa055c5b5c2a905bd) (ReplayFast.packedGroup 6 0x30f41a4834b1d0214140c185b90b6e13940e183d3098617c451e8788987b16a41b4836f1e2a0bf417c843d066e05ac0a38149050a081c169824518792dae61f816b028e2dac0a4500985ce432c84f832d0a360bec17c840708720f8c1cf8f4995120f2a6d4c0e51b523cee59f81849b5336a407281211e761564305824d1e9241941b7836920123f327a4c24d1b5203940908f3b0ab2182c12c8f4920cb1ee41a54f4986de3d2478a4da99b5241940c381b1210a004470d508592ce0562832c36f024242540724da9a0ca36a40c250699126052a832d06520d23f3409080e5210a425659f81cb8396060a842d06502420da4804ca9505fa10f4804506984b23c5412c812101ca3d241a483a30396060c0c48193029607ac67981e5042a39ac04a913d15123c941d68d7a83970d2c254824d01ca18b40d8817d02aa05640e5816708961ab409782ad13bd3d261b48a9505fa10f47a4506581ca3cee79d8aab200140ae0c4814b03d60da42d8861d85fa106c30e4b8d83122e3280bc2cd05a6081a714c2430472049c0614bc7850a073c16f4bc5978e2f1416f4121824238a261ec5fb0b312dae1428c3d0eee055c0e78b6a9d0306248a44b6b84722daa714c1831b530624072814702d2039263bce1118eb00447e1445388a6077417c83ed223531ce1ba836f1a21048607281b10eee0482605c4a101b52ffe0ed85fa97f705ec0a44bf788ae42523bbc56b0eed2fbe83d834d097a3c32332ce990022375a090c66502423cc40728aab1fed2fb636084e50ed12fae0c4818495fb06240a3412182422bf422b8a931e76078478a4afd9e4a2bf480b4bd39b6200446ac4bb999da3c3483d83a321152d266b98afd1b512ba66d480111aa5288e22b83088ccb06c407286650ad21dda3c0c3e706251dde0b581548ccb2d2463b906518e606c4072857102aa056c3bb836f0cca40aa3bbc57103620564107815502b61a441a58349154e14141d18313062e0c642258583039618f43378191053a1b8e87f86e28ccb31e463b8c7318ea0da41b9836b152a2de417e82f920d2061424e844106320ca414785570b061604280866f0cda070c3b4824f1fed17fe1a483fd0746112c188448b897a2ba2229c5ff03ba076c0a341ff83fe0522192c3ef0e81053e332862281cb053c0728a230f02114c5dc8183030e062c0c8824d17a643541a4834b07560e9c2548bed17de3da435785cd0916182c09784170896106c31e863705e60a34116848f14561ddc1924bd386de16bc8428f6897731e040a78a23036206dc5dc83490ba20e8c1d581931b0a422c67f4bb98f02114c0a780e514460dbc5dc91671ed1114e3c0814f01ca288c229818303262f4c5f3c3490b5e17625e9c3ab07622f4a229c781029e039451181b708a60d242e883ab03262f4e6c28cff1512122e04a919c88a71e040a780e514460da42298095233a0eac04c815d1d01114e1ba8781036e053c0728a2308a62a248b38cfe88a7459c6c2414f88a6053c2b880e514461e040c18187031606441268bd321aa0d241a583a3075e0e9c2548313062e1abc18c844b0df6173431e8637041e0a34116815702ea3dbc5ff82f314561384245853897a7060c0c982e706de16bc5dc85d90762466a229c57103620564107878108a61e042b881b102aa056c0a78a2306de2fac5f385d302ea3dba5dcc0952331174e1b782ff0bbe44a42bf8319091e0c4c19183a30db217520a7c57117a61e040a781830ae216bc5dc85d8829f1e042b881b102b2083c0a7845386920a561d185d3062e112c31e414f8c5a03942b88781036205540ac90f102b606dc17482ff0c16288c2d48375052a15cc2ef91290afe0c64247866706260e8c1a685d509521b6420b843d029d0a563058295065a427c8659147080615c43058417025e10d421e830d22de0a540b78e28852b36245448d0481cb288c3c080e508a63df41d5907b052a3db2229ca2301ca15c43c084531eda0dbc83d83a30626440c18c8c0b1f31114e3c08a2301ca15c417f8bf717f60ba422990c51f32177c86a85d907460ebc1898323063219b42be445385d21e0451180e50ae20bfc5fb8bfb036205540ac815b041e4364225863b0c7a174c36c8349218a114c7cc50d9a13e0c547cc8adf863244a2511c7811446063c0c185d106de0614007916a944743643058781031e060c2e88369030a093456f918f00020254511855905fa10243584a23831e060c2e88375036e06c4316815502b2363411d8227001e0aac6a98a231991464e1d58098a31f063c0c185d106ea06dc6c6800f1aa62a24664516787560d342549155825e112c83950f1865e45542038314a1b31e040c781830ba20dbc0c280e521b21e040728adf1b1a43860078e36a1b33f1c12c8f0e9f4f0b8c0034d8d87560a5256fc781031e060c85485d08f03463c8b38fa7231e2b7c7c191670c1643c47b990d90ab21e048708d0915123632878c2e720f60eb46c6800d000e00a468450d9a31e2b7c7c1916721c236345448d0903260dd40e590d906952b7e8c7916721e23dcc56f8fa7812a3bc473f91311ec12b7e2b88c07180a18b48c98fa715be106c21e8e091f6e199c30d81f51ec12b7e3058417232a12a41948adea327427c19684610626467c21c843d23260f9c2cd859702e61a2a8cfd19507c60bda8cece771dce)) (q (ReplayFast.packedGroup 6 0xdf63a781a482671ca42a98541114e0f1c3698773169200f40aa81b7036606d42a98541114e0f1c52782e90b521bf400d801d0f26254c040882f02660f840188397010e187c38984ef0ef20df2099c6ff0dfa1bcc2a482d101022b4c417885d02660f8404382370e920afc13e8103118d1e4e0db86fd05b60b445618b610b9e422c0b48b3b034a304c0c6899e8e53154c2a088a7078e1b4c3b987010dfe1bf437989e713c227944f187930e5217942f3801b003a204c4298133046e124c2188657138609cc14982bf0e9245e4044800901a924e64f286fd13ce0b44164869504ce270a3c9c5530a82229c1e387928da7229c2a98541078e0c645d983ab0da624e43c9c9590862322a369cbb307562d2417485530a82229c1e3803d149e1b4c0aa87930102284c5db47938b521bfc37e83dd0b9e1e4c56987a3091e1dd41934bb799160b441648bb68da7154c2a088a7078e293c5d983ab06322d2436989d30b9e284c4a98ac38e020b6c16881b716c2422c0b48b3b034a304c0c6899a94271bfc3808acd05c200f42a785410b42170c2e28ab30aca0e5c305860721da11e45098ac30c2618bc6514bb386322d2417085530a82229c1e3803d0e021bfc6268bb31272274c2e78acd17721684559856518ae181c3338c5897730b441648c5b176f09944ab4bb38e0224844fd8575010227f42188c5b0d2a061a218c7010b4210c24fdc9210e021bfc37e89fb0b9a280a5a4c5530a82229c1e3854f06822cbc3b98b4916952dae2d0912496973184624831b18692d26597854f0aa60d042a088a7078e1dcc3808b4906d2172c0c48b6b07562d2c61c837113aa422c5db81829697153c2a983410a82229c1e38b2f0da624e45a58bb696d7153c2a983410a82229c1e38b2f0ee631346198b6b12720dc41d889d521162d425a4c54f0aa60d042a088a7078e2cbc3b9870116922d342d08bb3211610c45dbc54f0aa60d042a088a7078e2cbc3b98549036e2dac14a831b16ad2ece2a988a70e022e062a4839d0b852d3662d8c450636322a5a4c5530a82229c1e38b2f0e0215245a48b4d16d625641d88b5121160e7430f89d98b9a27625b5c54f0aa60d042a088a7078e2cbc62686d3036e2d445a5c16916952d362a785530682150445383c7165e1dcc1d5831b12b21d6c0db816916ae2d2e845827496932e4c6194b2f987e2c560088b8092e31c041b483710b96068459942758e02154c2a482db05a209d2413c9d1104e25c24eac2db05ae0b441648b2f16520c6c59349d192421c0437e899b0b9e267a48dc5a300560e2c1b146d38da624842bd48c185a20b6c1a947738e021bf43b9892113a217344ea48a785a21c042d185c505b6170c1c581a50eef05a43adc03d02a91abe2d183628ba708fc34644e189ea136a257c289035510ce0ea85fa883b246c06e88c083a306fc0e88156874f0abc09343238bbe16da14acb4b169a155a0c8c6670afd057e0728789011e06440af836f052a43540c38f2d04b23fca14ad07b07560e8c1b781c3036217440c982951b72422c697415f82be0644072831f9e1e2aac7e342958ae20a54108c1b115d906460af808f038606441088193063e0c8c1a4834b075612f45a48b15177206c486a4323874e0dbc25783ab068a2c546178c3106450e9e54a8bee863f0644108808f0ae20c7c5f383a3062e112c54983a721aa3c440088dee874f0dbc7888bb3176e1d6a18fc571036205540ac815b041e0a541a485af06de0d342ea84bd0dea3c445d985d28423023c257818321a617441b78211063e0eac1a28b15185e229c200431f869a12f477c4211811e060c2e8836f0ae230242258317062a0e8c18c834d16d612f47884191811e03940c88211063e061c5f3825907562c54786836f21a90c7e0c4817d20d108460c8808f0306061486981b503661744126824f04b20dbc3bb8f1117663c342ac855b08ae0eac85587c5063e08442194191811e12bc2b8906503160644227818717ce0934128825907460e9c18b844b07fa100427084a9068a1abc86a86fb0b9a3c445e4863d083a08443b450658ae2023c0c18185181206c42e88259089605541b7831502b62b7c788500980223312740c45b08011dde04781831812174422b836f1e19113e0d8817d21090c8e200844f064505ae0b5877702ae052411c82a9044d36a65f5814698432e645cb82de952b115c839415f82be03943c4ce810f12060a0afc0e5167e308404780e5027a1a440c28183036617441b4837305f20c646d48ff30bbe44a454a857d0b6a19bc13986c70f761cec0af4da986d20be418c82fd083641c41fe83ff068a2dac7804c2181ca2cfc61080e4987b1b1c611d145222d30860c181b102d2054c0a4820f20ed2dae2ef857d0c5e1752453c44f217512b60c48b79029643540f5817d03cd070e1d88121836e02b65f38182811f36a42b5808f01ca30f46d4408f8386023c0728da902422dac1b7817b028e06240e5408f81ca36a409085a91e0a0d0c80482e90ae628441b48349069612a428284ad01c63f741d2808f012a46247488c211846117c0568309019a229a047c60b05ce0d0c003841708720bd48328a89073e05ec0478022a0cb0d0c017804102f6008a0e1c0e51b52070c61ec1870f1306c43bb44c392ce055a1e9c1930309070e0728da90ae604841fb869104b2) (q (ReplayFast.packedGroup 6 0x31a489d87010b962aec1b4841b05e51c8e03081b10e02060c0c3818906ba425c2e5471999060c6c62a404985a20b2413180488e0b199c31b46b98c161eaa35bc40118dd19ce18d83068cd3168c31cc76f06a7062446d8061914e018205dc42307f5018603085a106a602ec1718067807a1592030c06100ce31143bb80131825179e380834d0696248413a41b3830e24841a6406180ce06cc61f909100c20e8c0d98c6700ce30fc4b88348896b0dc41a440c184b63092030c6910366319c060806116b5030605d803d062e0304189427584ea060a206c70112b50fe649085cf12ad09d60c48718845345143b341b38d220b44164826506a602ec0d985e7185231ac12d840d0cd106ce03380bb007a18b4367877704ea0564171803d0aa6150416b82c9044e06cc89e809521020f2a0d9c69105a20b2413286fd0a92150426a8359137e29f2033c03d045218e4394820f02aa0fe436781b300ce1794613406786a602ec38086ff0c4a019c5268143072e172a1fcc2c905ae08a43168729044e18e425a80bb05c60d4c01e85650b420b4413286ff0dfa15242a08c67184a096c3398a87150a1a4c53c84d5227a0e8c1fc467384b6319c37e85490a82199c64d918b09aa31e425d84010c5e29f231cc03d02b202ec1718353007a15942d08c2d041e0d640f441b3845218b40d9422981760b8c1a9803d0aca168431c822918d919ae5ca83488c7300f457686388cd31c8c1fc46398c721794614463986a602ec2f3d0bf041e179c2f28c188bcf0d4c05d90bf007a1bf437f86590896083c1db82571836179612d81e8896b02ec1718353007a15942d082d10592099421486ff0dfa318464584b5190e0edc32c8c6f0896095a25ac0bb08523074645825b18c2320c37e86cf139a103649083f8875f27ec38086ff0dfa25b212bc4bb080106d60078b88836702ec1718353007a15942d084290366095c63581b518d9095e05d82e306a600f42b285a10e02095c654866713f60d2431c83690b9606240c185cf15aa15f212bc701036a2c441fc892113f60ebc0c386730ce2095c20686950b9a27f2206c6f30102005c2f385e50d6e1ae43b443f98e020d241a6836906ba2fac2e541b58cce1b3c31c41b3807a1bcc5838c61190e322c3678081002e1adc35c86390c7a19ac334844b15c60d241a685db07b212d40da81b30ed10d4e01e870105b60b442af85c30b8a05541fc839706a51016327879e87f31de41fc8921081a1c042af85c306d210141a48c34880b00f405d815507f210343bc85530a9e15242a08785036e0a521fcc7010abe17142e180bb007a1bfc37e815507f210a41cb84050102005c5018067102a3214382874a880b157c1fc80bb007a1de42028ab30c020cbc8c5860d007a0c54889844b166910161fc80bb007a153c2a48705062a444c20284468e0b0fe419780ba87f302ec01e815902aa10343bc87010abe17142e186ff0a9e1524382882718820fe462186cf105e3114500860b0886294c4f48617136d0fe6620803d0a9e15241db86070c9e30dc2218c45182a0c5c409834f0f261a4c4f783f913d520be4138c41007a1c0437f8667231a30e2413c6030c0231143678c428e0b00f405d8155081a1c042af85c50b861bfc37e85490a820b4416480171406205462086030c0a019c1c5804f04ca135438248158c1e184c52989b8902730dc2a48541186a135425d87928eb7309c12c8bda8e471c0437e87231399103620687010abe170c1c5875b118217123c2c03d005a0f0403c801b0625183663e86cf18fd103605d82e90e02157c2e185530a920e742e2804d03420da401e8541081a18341e583170c9e0562391c5cd138d183684c83a306922fd40078b76881b02ec17487010abe170c2a98549073a17140268047081a1e1416882c90c1a098c391440d85c6001c01e85530a820b242068095024a0c5c03a83ca8f0b0ba43c282d705a2080c42d47858e02157c17485c5007a1e140aa47b799161b3c64347798e02157c2e18779215a319a3c9c6ff0dfa27e44fa89f70d2a42ca3bcc3430e02157c2e180bb007a154c2a485410ef20f2c3c9479f85ae0b24113479386261e4c197839c8f271c042af85c503421e4c603477986861de41d187010abe221a3c9c0bb065e2052060c15902aa006c2a082c900f603040924779817600f418987010abe170c19785530a92422c1ce46d387560c1a05dc95501750df60308b6082671c0437e8826817700f438082db05a204cc05d837d0b8902ee05d88a718ce154c2a083c705a20b242d086d30b7e1de44e8817d04ca25a23bcc8a70176168463687738f6e2f0a369c133007a055416882db0e020d4c2e54133914e2d2405d8c671892154c2a083c70e020e5c2e185a118da422c5a989c9036e24e205dc1331692154c2a088a7078e02ec3698b5b0e02018401785a10f3d1b4e05d800102662d2454486d28e330da42e546d3807a05540b489ae817704cc5a488a701762d6c38c85530a820f1c16882c90da632844de82650a1902ee5a485530a82229c1e3807d05c20b24003872901760492394c03d02b11b4e170803d0e021bf42d085c50aca0624305860718f2270420090d1030904ce09989210756229c2a4854105a20b245df84312282136c13384c104be2712099cb49007a1c0416d82d1026616842e185c5072e) (ReplayFast.packedGroup 6 0xeac61f43fb8dfa15842b1882887bb31b41b78c44822f0d2c0338c6d0aea0c6403085530a92045c1cd911308360f74634918b07fe317a1eec41b007a1bfc37e860f0cce184c63586070cb2112c1ee83fb18bd0f7638082d705a2100c1038a18822f019c6368575063215cc01e87010dfe2ac417c8b4b186a0c5422580bb18be182c1db84030c46218463540bb8dfe0fec05d841b218e31a2033c11700ce020434986910a92150416882c909b6099c4dd436d8d9e326a190cb0306de2c12021c0431785045e03386910e0215242a082d10592045c26a8aef06ba05fe1328a80822f1bfc380806715f21f6418c8117007a05fc19085650c0a16cc1b482f9155e199c634836f18810c862af870100ce1f6401e85650d2201842d3417f8e021f64218411780ce1a44030803d0e02318c19087d9022e2bbc25d8c7106da05fc649436d810201842f341178dfe1c04033832115f2020434880610a92150426a836d1926199c3178c8f15ce181408b862286db15242a084d50632018401e86ff0dfa0edc3048c510cb20c6c08b911318750c860308c6300ce0204057c6930d2a01840d98c8c80cf019c18c8575015e0c841b643cf8632018418d872286db01842a9854106da218c1e3895313a50db634882d1059202cc4a9834d0952099441743218aea177c35a85ab06421a543498c9b0d220b4416482650d22018437f85530a92150452f88530736462c26a43218d2201842a985490a820b44164861f0736326c8c5826509aa20ba0e3c6cf0c6d02ce01e8ac8815f019c2ba86910632018437f85530a92150405780b30bbe16bc55e839b2226071c26a8af3097631e20e3c41b0aa6152403086ff157a0e6c8c58619193502ce37f85750fba019c18c8061007a1bf4059857b038e324c1db860918a2159432c831b1876444c20382f921060da45b88b58838f0c642ba80670af600c405980af038e1bfc37e8aff07ba01842a985490da21b3c2f787a306422af41cd91132316106c30c8c8e86431df40308b090de60f3c30c8c8f231630ec190836d0f2915ee03086ff0aa615241cf8b310af62af2391c2f9187502be37f87dd0dfa2bfc03080af016610c4334cc930bcf1b3c646457b85f20dc461d44318d22018401e817f8c121982059c69100c21bfc2a4854118e2135425d8af2815f177c2dc836906de0be461f406780c2318c2ef8c6680c319a4033870100c231b42d080ae80c319a4033806103621dca038c25b030d019e0bf803d00ce0c6403083150af610c42a986690a820f2c035807105c6001c05980208af705fc0308067063210c42a986690a820f2c035854f05ae036c010443180ce0c641a9c03d062505fe03081b102fe1c8c2188c5a82ff255403383190cd205fc8b9830107560c6c61f82e105f20e5c59983530b7e1ea44f6435385b6019c18c803d0e02153c2a082d10b8a15940d28169102a00943a6864f01721202033c06706a61c0401e86ff04eb0cf42cb40678cd2019c63082750bce0e8c033857a8bcf0d4c130c03d04c10d4e03082db05920d4c2f383a3037e1de4014874a8ef319a403081b10e02154c2a4839d2276172a3a5c2e3000e00f418b85410592022c03b80bd024918e637f854f0a92188c20384448bcf019c4aa857b8cd205fc630435380ce25543348c6104eb05fc3349172828b1bfc380803d2319019e0338638815f0d4c2e24067815e019c3348061007a1bfc37e82d10592157c2d0865b041e053413281450f361f6a0a2c06103620b6c16b82d1059230b4652818303ca06240f581f3028a3042033c5730cd2018401e86ff0dfa154c2a7854105a20b243008a430cb2188c20d80670b42053413281170fb631b48af8c7f076e462c1a083c7228215ea08bc5490a82100c26a40678c02290c33480610a921504033814d04ea045c26a42758dfe1804311841b007a1bf416882c90d5209943ed915f18fd02be08b80ae82ff01840d8870104ea0d22057c74b02fe02bc65085e7097a2f8a0bfc74b022e31fc0bf8ca50eef462c3b7cc4500222e220bfc74b022e32a4057806103621c0433381830b0615f40c4815b0b960da41a48ca1102a17348ab41178b4218e2033c2e700cd02be33480af0e9631b43348c350b421e4c3d58812815f19a43a58c6d0dfa16840bf86ab0c16045c2548c5f05c210041ff876f083602ba0bfc5a10e0217140c48061036209340bf474b8ef21d2c3bb824d232e01823bbc66910ba1c8c63586670eee216a42ec66900c206c43918c6922762172430c66718d1217638085cb05ea2aea42dc6690dfe1bf4543825b0e4630623a5c6910cd201844de86570fb60534430874b0cd2217442d885290bb19a437f835d0d262a1442dc6310e4631aa3a5c6690d2226f432b882f0e461d2c3338c6a8fb7216c3ed835d12c5216e38086ff10b60d743498a81150a15dc4a5485b9376214c2bb89610d2a2522429c6ff15e61a5453c482f8dfe1bf457a835d150d209e0ad8815807a055a409c01317e91eae380889e8f2719a4380855317011de633487790cd21e4c3918c688f271e4c8c5874a8f271a4433485490a820b4416484d50f56099c3c947ab8d220b4416482650f0b0d7437e87848f271bf45288a9d0d2a2a6a3c2ca590d26295a3bcc6ff0dfa1c8c635866715461dde3678c668edf27fc624474b8cd201840d88723186a)))) (q (q (ReplayFast.packedGroup 6 0xd240c9861f074a0ea44cb83dd13290c762a98541078e0bac247806706390f7635a86bf0cce19c455286dc863b018438082db05920f741b4874d11da31543a58b51037e0ec418e474d86d21b6c18383ad16b61d2e014808b22fe014a36dc7010db51c66030870111da315455c8aa90d6a248486a914087bb1c6462a83dd0312063c3d48bf08e332e4c1a483ad16b6422c0d881830af706240c787a9180d0bce17582f30af6154c17582f318ae123c3808541078e326c36dc5df07562b3c2d88303222915ee62b907d0691123e03082f3191e307c5be806103ea079c22ec25917a10bce175806105e63144247918b0af61b6c030803d0dfe1bf4225845d14c51b6e030918b18e21bfc5b182f50802188c25d8603192d15ee179848f2316444c20d806118e200f48af8a6307f9123e03082f3187600445be42f380ce15cc03087010aa6153c2a482f3091e462c1cd83410af616bc2d88a9e8af71c0454585ad1519123e37f806705d615ec311841b007a1bf42478659089600f48af83091895123e03382eb05e615ec37f848f0c4512b622b83fc891f106c2b987010aa6153c2a083c7091e13542ef84ad159e2a442d8834105ea2aa226acc7913820ff2256c18f0a9e15241d58c1717e212b4222448f80c215242a082d10592135413286db129e0eac24746db8a82153c23c870105a20b2413283490b5e16c41a68ae715020d744a2457b85a20b2430086030c0a09942a4854109aa15cc0308553078e253c24785df075642ac4ab8944891f15042a78479091d0bce2a9854f0a92150416882c905e61804301860508f2135413283c707ba123e4e088c319410bce179918b0aa615041e383dd165d0bce37f862308360bac03385530a820f1c1ee8c79030a09342478c3f06de0bca247c6ff0c46106c030803d0dfa0b842b285a7225e0ffa1eec1830607018401e82db05a206c44e8874f034d0bae62482eb18d6319c0308c6300ce177c040857d0c5e0c22175cc4900c2318c03385490a820b4416482eb0c0e1824636826509aa319c57887da85d700f437f86fd2266196205dc62f0605019e24782db059202ec2a98541078e0f741d781bf00c2019c18c85730e021bfc2a4857b18c62d2c62485df22262b3420d82eb06020e7c1fe8ae51512101c62f457b875e06c403087010dfe15ec43185df15f243542d881828af715ec1d743dd8aa6123c2a083c700ce0c642b980610a92315438c8c8d18ce30fc17c8369073e0f740478c9c87bb00f437f86fd0c0e196c5b88b5b2116022c0a6802280cf123c033831918da0f748a08348891f0c64033848f07ba31b43ae835287bb018464b836905f20f72368cc2d007a07943688ba9062a112c23b863b19511b460f586ff0c7232943158625083618041fe845b195118e64928c2c891f18e436d8c790da2123c18c803d06260e8c18a844b20f619ac61f46db891e02ec18c86da8e47063c4d646d1863202ec63380b3091e177c01e86d08c73123c05d83190c721b6c0478c668db700f42ef80b30da3445455f857e8c730edc24786390bbe327231cc48f007a0edc05d83190afe056c64e80b30bcf247488a448f8632018401e8c6306260e8c247857b8362158e37e818721a20d322b0c2150c75143e37e8141030d123e0308319007a0c5422586fd02b2083c60f848f18e207a40a0c24d0281123e16b82c9076e11c4113443186d21e9c1ee43d780c20b6c16b82d10592325c0c78c10864318b4370418b8c0e11f205dc319031600f418a8321017612a42ba806707ad0fee8a6818f03262c8a1ebc2d105b601840d387010dfa0b5c16482630d5a325c6088359031e26121e7c54905a200a40814321807a045c0b4809f02ad09ee223911283171bfc01e86fd031609ec303865b017612a435682d121bd0c760db89e084f7062c2b980670632018401e86ff0dfa154c2a48c6d169a316c170911308360be41b4839f04f618242b28659080e2dc48418b6084f7316c63f834906020ff20c5c5750102019c18c857303162d3465491130cce18bc20d8ca523160ff463f418b817612a42ba80810dfa1ab4126827b0c06062c3338631052b07a4613427b817612a437e86ad049a15d404086ff0316199c318827b18ae18940f581e3182d09ee0c5831d063615d4040862f0cde154c2a083c7017612a437e86ad049a123c18c85730a9e152413d83cf05d62a3c0c2818705f2064c0d8829521162752175c31905f22d2a13dc0810a0e018437985530a920da41cf82eb18c62c1463385b3154e16dc36d84e504f61da2175ca8f0692061c1d581b121162d6a0c5c5530a820f1c2ba80810176141c24780670e021bcc5888c6b18b23274853831d159e13942ec8795053a1f24370411782d2009205dc0610176318c18c811701660d3208bc06118a2425c1e740bb8aea0204247806706321c0437985530a9e15242a082db05ae0b4416481170b6616d41b483d705f20c841ee818b032602ec1b78373164e0d341d1850f0a721f5c1a98c332192022414a808b106d02ee2b9831906d20be43808aef007a2d2c61a82eb15b60c5422584030176317a08bc067063215cc01e85530a82045c1b485b105f20f741fd84310ac230d41bc8b2b062a0c4c22580bb18be182c1db8565155e199c1e58c690c72420a2b0c36f03060d344908c3e88632d2c1b78c33069a) (ReplayFast.packedGroup 6 0x1842a481330a1e10c41d8839b16aa10a41db86768a1f0b6c16481bf0aa615041e5882f00ce254452785b1069110c6490896f080d0bce04782f2880f1c0449089d8880b019c02184310535072e021829b00221e9c622413180ba0d22096c0a50a820b2409241138bbe3282025c0610aa61524025839e82233e9c14d40f78116014a025ca89073501160528541059245f409280610aa61524033861f073e00c404080170b5a010c37e86f303960114025884d108e2144096827d09e603ec026872d0e5e435c3f387090f7e07341f087430d8e044408982bf0cea1d9a025c045039601842a9854900ce187c1cf80310736020400b85ad00861bf43798131046e124c02584050222044c07b840704fa13cc07d872f21ae0afc2f68766880f224402687fa81ef044c24981310aa6152403080670c3e0e6c174839f0062005c04086fd0de607341f080f7080e1e3c3848088880f13cc27588bb05ea232a202c2e9006223a4440804d04fa13cc40280fb01ee1cbc48a87bf05ea1b1c3088928809701140e580610aa61524033861f073e00c404080170b5a1bf402588e91102013413e84f3100a045607d87430e121cb2025c493046e04c42a9854900c2019c30f839f0062020400b80a50de6029c05487450096013420281cd07c21d0c38a87092212045431e867a822b1b0435f8707022a1e3a202c493046e154c2a4806100ce187c1cf8031002e0a6c37e87fb04fa13cc07d879f0e5618b41db91090cf6143c30883fc8097154c2a4806100ce187c1cf80310102005c2d6804305360b8c37e854f1122269413e84f301f61cb439787090f7e1d0c36388110c1e184402089a1000e101c22340458aa6152403080670c3e0e6c174839f0062020400b85ad014a0a6c37f86fd008a013c02588e910a2204405380a901ee1d144d2898b080a0c3417a8623133e01dc4d0805d0c222d720e5c54905a2449c2a9854900c2019c30f839b0102158c8c5866b0396199c52041cb8cd60a6c41785530a920184033861f073610a404080170b5a1dcc021803d1916072c0c2466b85360edc1fb85530a920184033861f073610a40408c870bbe0bca2b1c0170a92150426b866b0ac61844287882f0aa6152403080670c3e0e6c14d803d0dfa2b8425e82f515ad19ae41780a5053600f42a785410c5a11f418b83a313ba143a2b1c5490a82135c00b8043105e1bf42b184bd0a1d158e46a885f046e124c08c450f8536154c2a4806100ce187c1cd8429010202bc637406780c2307c4178c8d00ce12a45e882590365019e0308c1f0086325c0338c710c160a6c171803d0aca1bf43568a49049a2e7438c81e880cf20bc0308043192e019c6018c8d0ac6143c490866b0f25158e417804300c2325c14d803d08960c5c1d186fd0ac60d340d884a902b21ab4107824d03d2307a033c3f700c2010c64b882f0dfe153c2a48067191e180c311844520e22f42033c0610f06324c0218c97053620bc01e806708960c5c18a83a306322c3464086670ac606c40aa878582b6160a033c0610f06324c01e8b0d1902019c31dc6670b062e0c31d47838086018464b829b105e00f437f86fd076e181c6388c8d0cb2112c0808c8f07fa143c21189210cd630ea30fc7730c3d05163808145132226a42d589a6828b062438090750fb9010e14d8145008513c62ef894084c32dec0308c8105ae0b4460e8101190a081c35a81f51435040601e86ff0f0502be2ef8c788087098405780670d220a6c0218657065e1e12021c5530a9201841cd80af09520d7441784c10d22195c080804317a102be34885490a82136c417834b04c21a4441784f10cae26ec42d80af0bbe0dbc61f40af905e01843be80ae90b7018437e877314fa1df612f8bd089e30a6c854834b105d02be057869c84c326041d184f104c20a6e2a98541078e0a6c41789550efa2174430885b0002320c43188db00c20b4403c813301161c5a431cc8300c2320416d82c916ae06fc0db883690c3018414d8c81105e41ec61c485b90ba1df4030829b190220bc38082db05a2216c0d3899d133616ac1a4485d853645ca42dc061007a0b6c16882c90f521d3c0d58a89037d1df614d81890f521df2429c701007a1bfc5168596906f1c044f283490b5627823bcc0610ef120be417829b12aa3182417c061007a154c2a48541105e30d419787a7062a0c4c1cf83cb01162a2458c8020905f004c5fa882d807a20a63a787a9104b06c489d481587460c1a409ca7b01ba234a3efc47108311e6e3cd8ab68fbb1c0441647d985b60b5c16882c90fb20dd4593836f0fb3018461d837116611eae2e683488f371bfc55e85ad13291e36884878c8f27004c61d477d80c2209464047799926063c6074773810216ac00b462b83d6106c315474d8102005c2ef89648c6f018437f86cf002e18dc20083fd0c220d7420d8c8f1776079a38cc061007a1bfc37e820f042a44fa36ec90711f202ac42446db8d262442247c02b000d0f760c78184875300ac1c38362874b16bc2d68a60863b069c028430380c21c042a9854105b60b241e581bf16b2177c56789e10f5e2aa42d8830285e732741db8c7885d70eb4183429b85e6123c17580610aa615242a083c7063a0e7c14d871906ea2ca214dc2db05a201840d5829b07561b6c3ef429b85b60b4403081ab0dfe1bcc599829b1616)) (q (ReplayFast.packedGroup 6 0x30b43b7918b18fe01bc08c820f02d2055a037cc7f02022512034c03d0e021bfc034806f00c2325c0418ca10bbe02042af86ff185a04b465486670c62329483b862480df018464b80431942177c037412d985a020c2af803d0dfe1bf41db865b18fe083c0808ca50c720792041cc2d01060edc63f8101194a2494616811186b2079a041cc2d00c2325c65085df010232a404181110c5e18c4096811918fd04b602182e5007a281208cc6ff07fa18ac0f241118106018464b80431942177c172803d05b60b242b286050afa31fc18c83530da20f0410781bf02b1020e65482d1059209940308c971942177c38086ff194a199c1ac8a7e80df15f418c835301660f0488a81b716c101a68c68c8a80970d9c18b84a9216d01161918ca0808720bc02580430536154c2a4806100de0e6c1b48045175200f4034834880df012c0e5406997c60e8c838913d18fd019e38086ff0f35012e025806905360b8c4178007022200a4287829b05c600f40348007022204b42b282db05a2018401481ab079e019c025861f010620bc3808119227a292403786a7074a2c7c5eb819303150466041829b00d20b8c0038111025a29ac16d82d100c200a40d580670096187c41787010a92150426b814520fe062c0c9811883171eac4c9412d8dfa15242a082d105920bca08cc82f00ce057c59b4111853600f404185530a820f2c89e82c90dfa1524168837c8097020c034804b0536154c4178067007a15041e58111062e44f423b815f16bd044614d8553105e019c01e85410796158c18b913d08ee057c64e408380d20114417811117420464041804b0ac62d0208cc0451742019c14d882f05b60b241ba836f16362e44014842902322d040df8b990762177c3ce4083808a01a40888ba1105e154c2a082db0592020c0148b41079606fc1d881b713ad020e2a082c9024a15241688103010501a6034812c8267109c1ff412d808a20bc033829b007a0b5c164840b062e10741d18ba5044e05640d880ad011d01ae21381f5142901a637e85490a820b44164809506f9011637f804500d201ac0c58aeb025a102c088412d808a062c37f812d12760b6c168806100ce04cc3808af90b5e26c40d582c9005200fc1d781bf10762d6c02d8a00831701ac034882f00ce04cc1b78369008a029414d82e300c200f438086ff05b60b442d585b115ca26b40c581ab0aca1e9c61f83af0816420a202c511053e44aa035c405026501a603381330ee601a431a862d008a029437f82d7059201ac2d58227149501ae03381330ee601a431a862d008a029438086ff05ae0b241138a4680d3112c099836900ce010c14d806908a201ac1db87a7155d01ae63f841d18f901a6021844b08aa0a6c01e831700ce04cc3b9850b105e0dcc1ba836b008a1bfc37985530a821e543c787c90e121b8415b829f053a0f2c02c808500d216ac500806b107501a638086ff126a01a441a445596262c4420ec03d0dfe1bf48864133826620bc22a834888171bf42a4854105a20b241be840b0839062e2a785410c16062a1d7c0450aa6150416d82c9079606fc1d7456387621eba22ac5530a9201841cd829b065e02ca099c29b0f4e011438086ff156e019c30f882f02661eac61f413380ce011438086ff156e187c4178b150b9a41ea08cc5530a823d22022c045014a0a6c417803d0aa6150416b82c922fe04cc08c84550222158c1db8227083a102c18b83a30796056403587af00a5158e02285ed08ab010c5f18455008631fc417829b007a19ac22585628cd72a4c4174563862e0e8c4ee445580860a6c1db8ca90c62010c1ac81e9185910c645e891701ba296a0e5c04303962e2208cd17f025a10c416d82d100c206ac8bf81330aa615241cf8111025a010c16b85630cea046433583fb0c06115233ac0610aa615241cf8067105e0dd43ec8b2d05fa0be40af912102022cda335c29b22fe04cc03085530a920e7c088812d0ac60b6c16881ab00861bfc2a782d702320fec0a582070c461e9c22241198a9e0b5c05280db0a921504168888b132e238c4278237092602a44c7847d0c5a046430786110c26111c10389768bdb0b442a486fd0a820b241be45638c16107416d82d100c206ac2a98549073e019c41786ff05ae0b2420482630c460bf410387d902960e945d683fb16ce2ec40f88974883b1bf416882c9080d04ce096917f026610c4041c2db05a201840d585530a920e7c03386fd210e1ab425480830ac60e9638085ed083a0e9452e441d8e0210742d6891901ba22fa2f6c97f11160374471408380ce20bc041834a8ac701842a98549073e0a6c417850f8f4e1f62218c0431676018441789470a92150426d8be30aa60e7c03382db05a20b240d58267028a064c18180e312fd04ce8bf81328607219c47280e111c10bce305837c826700a4417806705360c0c218813305e510c618185410dfa152416882c907ee0df626b84068607154c2a083cb00860df44174133853600f42a980290a820f2c18b82c90dfe1bf416881330c06188c181840784c61ab2181c5490a8206ce20184d6826700a416d82c9037e154c2a083cb025a0114033882f00c204cc0238a0703660c0c3ce85cf106d0c0e4178303161a2d5a0d9c82f0e0224841d885cd080e2d144788897068a03740d9413385b60b240df85530a820f2c033829b105e) (q (ReplayFast.packedGroup 6 0x10c00b85a511f9005e034804500c21bfc37e86f305b60b44164817f0106020400b80c10c0209940278c8d16163274612861f0b5a1af435d825b150e26240d381ab009a2c344118c83039a0f840f4812d0cda19bc10984b10ed1013e04180170102011402180610dfa0b6c16881cb0302187c2ef85ad009e062c0d3899f069e01ba0c5cb0d22b5013e022806102fe020c00b80810302062c35d86bd0b5a187c16882c904ca1bf416d89890d3e06ac026804f097e06dc0188823022a22da0c0c069018218040308180839724840c5c06901821804030818b03030604649418b8106005c04085ad0305060616882c904ca020c0bf804500c21bfc37e8c1f04b618dc0f48633150d030616882c904ca01140418017030201840608c8f12aa1d32060c0450106005c0c080c100c21ad43be418180c2072c64640c18106005c040804500c21bf416d82d10182323c2d682610e99030637f86fd01062a1c00b817f07ee153c2a48611088e29ba041c17f008a018403486ff05a20b24041860104ca060460f8c8f04b603040308181008a01a40418c1f04b605fc3008c8f05a20b2413286ff05ae1a4c85990b1040e282a0c0c17f00d2020c300804503021ad461386930d2a1bfc37e897d080106061ac804503021b5c36a82d1059201a4041826502fe0fdc021803d0e021bfc16d8a810b9e17342ef89cb14d206fc02c83c100e6243c0c5864f029a0894539859904a5062e37f8a850c5a1bf42a785410cba28bc23d822d014a086c08f87370ea9060616882c900d2020c132860102fe011403086ff191a326c61286b504b6030654286ff0dfa07a4107865d03ce112c30a83fc8107020c64e81810c62030402281e90315060606086ff05a20b24132818115090306022808301810606041817f008a1a4c09640838a9205fc1fb8541008a020c34982d105921b3c13280611926062c12d818109b226ea0c0c5ad0b9e0602041c0450d9e062c12d82d1059209940308c930e022a042e7808282ff01a4022806103da05fc302860904ea07bc334427586da328a0f7c1ed00d205fc30480450316096c16882c904ca1c0437f86b5150a2a040f78275193a199c64142758bbe1eda0c5c18b184907be58682d1059201a40bf826503da1824022806105b6069c4c3818f0ef21b3c603417f83da0114030806900861c0416d82d1059231c463c817f0c0231ec1328c1b0d6a096c4d98a810952173c2e680af0a1a272c63781bf0782214c62541ed80d20114030801703da18043048c7b0d6a31c20f6c0170102011403086fd05b60b4416481ed03de31c42d682651836096c130c989161a069a0f7c01700d2011403086ff0dfa0b5c16882c90c0a09940f78c1f191e096c5868a87040a184c50741ef85a20b2403482650c0a1c0401e86ff0b32005c040804500c21bf416d85ad0d6a454c4c4817b034d07b6034804500c207b46408c8318de18143a641ed85a20b24132808100d2011403086ff0dfa02bc30281ed183e323c649825b0cce2a1a0f6c0170102177c0e5c6b5193502be03080af18e106d685a81e483171b3c614417f8c1a31e20a2c813126104b664e88991849046606f88b4822701840fa8b7c80d301840348045007a307c12d811303624212088c1111395044e03880448223273434989c480df1bf41ae8695135501a6034804500de1ad464d8c250dfe18940f5811080df01a40228c2504b60b4416482650af6018416d8987034e1a74022825b130e1bfc54287011502005c58586f30952141c0378a6109c60f6408987db0bd6050c3128a0d0302326c0f681ef053a19c43b44113961a320a037c3690b7101a602182e5007a1594022806906ba010c16882c900de1a4c040861f0b5a0d441328969030101be037804500d20d7438081130106195c5404113808a01a41ae803d0e021bfc37e82d10592196c107826513962a040a685df0b3207a460e4083808a005c36785df0f6e2c343bc818080df011400b806906ba1c0416882c90b9e05fa034c04500d20d644d9406985a20b241328045007a1bfc37e80690cb201bc31281eb010630a4080c25b03cd020e27886cf0102005c30f85ad00860b94030803d0dfa0b6c168856506aa29f44d5825b034e2c3460e40698dfe01a403786230c4a106c0f580450226040412d80828203153c2a08c29182a13c48c581011839044e022803d0e021bfc041825b185213c43678c1d0ee6439c2cb4101885211e2041c045131a079c614406f808a328c8a9898c80d300f437f86fd0cb6083c0349153052901a637f86230836189401e86fd0cb6112c16882c904ca011402182e505ae08942b28069076e01bc1ad83550c3e0fe41018b0d0d6e177c206814d028e06240c0804504b60ff460d406f8dfe189416b82d11376177c1018b0d04c231ba034c5530a9e150423d918b10b2027c4aa8341022d011601e87010dfe1dbc0228275191501163b78061192e0b6c16b82d10592011417c8319036a304403481130b022e342db406985b60b5c16882c9036a30440308c9700d232943b7804505f20c64815806f0b02056c0a381ab0e962d840c181b7194101be0308113192d01163b78061192e010c1b483871676064c02240698eee0b4416d80610106069c1eb8069185a31fc37f86fd0a9e15040378101023211e465489a30c622692041c069007a) (ReplayFast.packedGroup 6 0x1bd42a882d5025608cc1158237045e25245148a791412173c53b83e10be21a3432b862d0c9629b43728a71090a2a922f8c5730b2a17c452887a309221e522e7c55505b2164488d4111826a04dc381866f0cda22bc53d827d1212144414f813b103e1bd42aa82d90bf629dc2e781cd07c2044409c88570276207c09a890902560b6416381bf00b2047c514814d129208cc338c0870e121c1a08fc0a70456428408f466f826a04dc34c8695028919b609a81370d26046608c890e8cd72f0458e8375179d19a61c383a906ca0e9402782f88cbb115c568431d85b20b3c09b813b063913e627b8ac6840b13e4102447b8a2611ea32dc1b70bb1195e12286210d1d193e21f8441009518e61c283648c6f0c541f283168c670a14101462b86ca0f8c1b3461f8b422b1a306c4f7073d0f9e1f385fc8bef188c2f6c2450c5117ae1c383608bd31694354421b87c6182c059860b025e086c20b45e7886a444a2d8c1510a2a0d922d7ca2d05f1165e09d813700a5160609d813500ed15ee09d81350ac70f0403b455783e2079a2a9c1350272025440b454f8d6a16e22a4c135027203145c5454186122ef229aca450ec5143e13e86c68a1b04ec09c815b004d13fe120823902ad13c60d0814a836713d428981b2835b007c01283f30e8106a60d482cd035913a611c814889c7009400f849707e6012a26ac3b30ce512c60e683e10be112ae17182e507ce0f1a241c2370926034c8c0808688ff120c29e847e88bb08dc33d4455897e0ffa228c387107910b624e84950629067e29d8547079506660cf8199009110a60cb819d00910e9601683c106c50bee171830d074a0be427d82fa88430bcc3c085fc883f075413582f304d1107617985fd07ea008a206c3a90ab2055a205c56b0b35101e2b790e887f708840ac43f988b20ff21ecc51507990f5e1eb824302910f5e00f871b022d0f3e37886b2876f145c35286ec875f128c24f82fa874b018428d82fb092a012a1bec2fd06ca0be424e851509ea0f94025436d86260c5c033c51300cd0d7625d834c86b708a4363435989760ffa081c4ff02050d4e27e8102860305e40a342f387e217f216fc16905bb051c142814885b7148437742d78a421bc2168c17102a50b26269812e80cf125c033429b87620d3214ac3830656012a13ac13b027205a400f412d8ada04b2135c3e703aa17f2134c571062509862ac85c90b8a0fb42fe425387e217da118c51f0245086e24a82138a36012a105c4d306c90826014808b144e014c102c289224d07be01685a506c907b6325916e8397126434641b58a5a14cc29a8695052630f20c5c09508e6182420a418184921daa0bfc4f3228a435c364825f01f502d605a80da82cb08c4309867a82a30e143574141892e1294063412d88ee0c5a089c4d30c160d94000841681830e5c17c40b389ee13ec20b40af82e6087c0ab4017802e2f1a041c01716d9020600b907880df005c2554067802e1c7a030c0170859013e00b910e8097005c2ab4049802e0b7a022c25b04be3792021c269058209aa01ec20b0596082200bc6ff0e0200f400b80450c06012c4168c0d008632142cb8013067a3102021c0170dfa0b44164840700de010c00b85a50092020c02286030096326c2ef8081184e328c25484010eb6273a025c083002e011430180430b4a1ae403087010dfe153c2a482db05ae0b4402781a7040a02bc02586670166301c2ef89ad143a2be41fd85b10c2e019c56c8387088502ce05980af0096199c16b8017008a180c168804f040a0b6c03081a701061bfc0c781f312f502ce057804b0cce0b4416d8061009e069c04187010dfe30945f285df0e45012e027803d0e021bfc0258be5183a165c009833d1829012e0278083007a1c0437f80b30b32056c034804b03d209645d6404b810601bc37f8701007a16640ad80690b2e0c64057804f041e012c5118bf08167013c0418c01016601a41078826815f0b5c00b80450c060b44027820505b601840d380430b4a0124041803d0e021bfc64e8c290ef2303c0a881f302b625e42cc85df190d013e02180170b4a0124027820f161a02cc0578c2903d209645ef40b3983a07a412c8bcc815f013c1078083015e177c0da8c24815f01bc027820f11ae115c2258667007a15f418c8315182e07a412c8bbe809f020c02780af016603042ef88270321030605780830166199c0378043002e169435c80490d22153c2a08b0b009611e426a88d9083e10842748705080217a428381648167020c02180170b4a012464e9115074601bc02180170b4a012464e8083007a012c62c83b316be00b41b381570952056c2008301225102be0d88728809f01bc02180170b4a1ae402486fd0a9e15045868c1d009611e449f8141009d012e0378043002e169401e82db059205640df802d0782012a041c0610106307c00b80450c06323c08981e68107018422e8c1e80df010c00b85a50d72020c62585410a9e012423c80450c0631ec0308c7118fa01bc6378667007a1c0437f8c79015e15fc2be8ae502b60c042f340838086005c2d286b9008a180c63d806118e2012463e806f18de199c63c80af0afa0c641a980b3078244540db8b5480df1bfc380803d0b32056c0308043002e169435c8c71008a180c63d8c1b00d22c345fe4069831e0542027c6ff03ce0ff430a82dc808b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3c09c816510ae0a3453c8493046e1af409b88af0276207c09a8909025607341f0810901a203bc0799186821304e442b813b103e04d448480ed8216041c24140d181da0f840e68769057e03c407a874922f21d0c08280d081db073407640b7839a124c11b827d016e03b6087810d02120afc3a491790ce902de13e84f307c2073424982370ed214e408581070fae1d0c07680b6851b1af40b2813910ae04dc457813b103e04d448480bb0aa20b5409586d5051a08cc115822f129228a450485cf0dae29dc38183e10a220d6c3458181102618b452884f3092210121adc13910ae04dc4578135121204ac307862114da204c276848d06b51af60b2855505b21bec147c5fb14ed0a360b286d90daa0a3409c8857026e22bc09d881f026a242405d855105aa04ac16782d9057e445c3b187490a66451439d8a510d7a2524147868f102615cc2c784f30e16058c53b813d07c216b40448983006206ba35ec1650db21b5414680bb0d791b6609a8909026e0a7c14b87030dae28a236ac13702ca22bc09a890904fa204a35ec13910ae04dc457813b103e04d4484855102560afc88b91450a66294414781808a6745e43a484910d750a3e307881309e61b1a146c13b103e07240e689490b9e29da0b2c0bb027604d40958137090a059406e82710ffe0a3c29485330a5a123424484910926249c4958913125e0a3429a87030aea1b4451581c9039a237c35e892c8da3154409a8233045e237c47b8621030115d62a882d5026a1f2c3e086e10c5a1a2c30786d08a6b150c16386470de10a3609a8137051a0a4c47d842b8dae1c0a147c13502ca037409d87ff04e2121416a812b026e0b3c14788df039208cc29a87030d7224b437d83e108ba0a3447d86d7125e15dc2ba91870112026c38a88f722121cec33f842b0c1e1f422bac233039204d409b82cf05b200c401b80ed060603540d78721027a1cf4215445d8466072415f845d0e9215d229ac485046604ec09a80dd0ffe0724138812b0aaa0b6437a829308ba0afc076874901120f8436a428f826a059406e813b0ffe121405d812b026e14d414782b5045608dc47d892f0b9e24b41f086d70e0612c4316864b1256142c37087c90be21e52258c135026e037436b870302761ffc1f082710aa20b54095868d22de17c449886ad0ae6183c65386c70f7a1efc51e87950db212c236bc543058e1afe32486f0851f059406e81350d7e0a3c14688ef029a23ea35fc16501ba04ec09a87ff0aaa0b6435f81cd0dab17ec49646bf82ca037429a813b026a1ffc1388485017615440958a2b0ec60afc3e08a450e921aec48986bf125e060430785f10da31b1c49846bf82ca037409a848502761ffc095853504e21d8c52282bf0e921aec48986bd125a28ac3e0816504e2037405d8135026e0b3c16c85f112621c2c36386130b5a23dc8a183028d7b155416c859322351aee1ef867b81aa15d607680888a6b04d437d86f9125a173c4974165826e0594469445d839214d406a4219806202220b2c135026e21e4148813b0fea12142aa82730432234411b849302ca11742b9867b0d5a124c11b86f70a8604ac1638a2b0f6615d222ec2370926059435686f7026e04ec3fa85430256155416c82c72236233c0e68a2b057e1ecc3a4917908ba15d635d867c88bb1f0409b82d90aaa446c46786ad017604d42a585751172117436286c90cce18442778c91119210c430382f521d61ac222ec13705b2155488d88cf0f6604ec3fa83e1092608dc37b813510f204ac22e8539021a04243a1800901a111762498543058e1afc22e86bb8c5a1bc20b2c6f7026e04ec3fa813510f202ec2a1812b0aaa0b641638c9502ca1bb438185110d7615cc88d88cf039a177c37146bb826a04dc43c85110dee04ec3fa812b0d72233c0e683e114561da43d986bf0cfd1ae62aa82d90bf5059637b813702761fd409585550c5a05942b9867d0f6628ac33dc1c5039a22345ff88ce82cb18b405d8c950dee04dc09d87f50256155416c911b1912233c0e685770b5a28ac442888d0f6619ec0b2860f14a6227210cc2730dee04d409b8879052204ec3fa84850176154416a812b0aaa0b6410c86ad0e063254357911b0d1a1a3c64488cf0c5a183c2ef81cd0dbe1f1c3e5914514561b1c11784eb113a1ade31088c88d5f04ec09c86af0b2a007a357c13b0272008210cc543058e1bc413986f7026a04dc43c829102761fd4242812b0aaa0b643168649114a029c11585fb119e073412c875f230a086205dc543058e1a4437780ba8d4f04ec09a87fd039a242a352c135026e243406f88b2823304d409b81188cef04d409b81391086037c42446758e8603b4068462f91a2037449745f181ba13cc4984485826a04dc09c884b01ba2112088c6f9046e124c3c6867c817704ec09a81370aaa1c0c337866d103e044405d81c5039a25345ff8a76817704dc4578a7b09e609f409a89090a220a7c09c88570276207c37a812b0aaa0b6424282bf14561f2c3d986e50c5a17c453b911b0ae602ec53c858f14a20f7c2488768817704dc4578a7b09e604d448485110272215c09d881f0dea04ac317849314e21e5433f83df07aa1ad452880bb14ca0c3462745f1825628ac3d2813910ae04ec40f855105aa0f8425887690ae6124c3468a78890b04d44848511053e04e442b813b103e) (ReplayFast.packedGroup 6 0xd842d28be105b6165c5e7813b026e0b3c16c8b1d035600e40c983d1111a1a4c44740bb86d204ec09b83430cd6015c0c480530052016c5a14033826e02ac5e7805f027600cc0c48193163a05f402840338156017c2aa854b006602ec5e0839f026209dc5a140fd827604dc07e40bb815606bc5a18183005a04ec09a80ba835f017c02dc05b030500ce055813700be0b3c16c81af163a06ac019888a835f165c0bec02900562d0c0988bc0822b1a042cc411189760d2a077c0ef175503f6015805081df004c5da405f81de06bc138811101fa017c0558bcf0a860b1c5ea86f10c0e1ac42d28bc102fa04542d581b51686086413bc0290eba160210cc135059e15542a582d9073e06ac47141b587620d2208ac543027604d4167855505b224c440188e709ce06ac018811500b20ec41e5892282fb09c409d813505b20b1c2d6817d032624c440188f309ce453c08a41af81de04d448484e702761ff408880fd00be02ac5e785430aaa152c1638bd50de205842d28bc1121e09f42d5890106920e7c1d880310229058630386b082231ab407ec0ab026a150c1638be101fa043e377810982121a5c34a893282131b6c48440fd826a02ac5f08543058e24c448786990dde24f202fc0ab026a155416c805f17c217ec485892d0d2e24da02fc6ad00be02ac5ea86cd0ba9017e05586ad0aaa0b642fd83a3027604d440080fd11e201ec02f40fd8d9a06c42eb8bd481df04d409b855505b203bc2fd887a81df04d409b887910da02ac5e785430aaa152c1638bd510fe1a5c2d585ad17c221c443386ad0de2181c35885a517820e7c023834907460ec42c08b42817706c403a405f80be2d0a055c135026e03bc07e80e301c21ae443d87cd027221042a182c7021e156408480bb0de2194442a8653019221dc43580ab173e2e6c2ef8b968177043c09b80ef01fa038c09a80e10d7221ec05d86ad192a327c2ef856b19110426087855b0ab2042409b80ef01fa038c09d813501c21fa435c887b07c2073437d8139108202ec2a882d5022221fc358870309ca09cc64a8c9f0526177c0b08c890926159c345887c821f042409b80ef01fa038c09d813501c21fa435c887b07c2073437d87cd0272210405d855105aa15542a5810f10fe139413981110e061ab41498c95193e16ac2e6887110e6058424684890922124c43a887710de21f417a868b0c820e6c1a8856482c304d409c81371082154409587650ed21f0c11582370dc221ac43e862d22dd044609b80ef01fa038c09a80e10a9621fc13984e5021204ec3f486b910f60f840e686fb0176150c0958555058e1bc437781110c0e1ac43b3878f0b4a451438486c90b5621c410c839e822304dc09a81391082122424988770a6a21f2087c109026e03bc07e80e3027604d407087e90d7221ec1f081cd0df604e442080bb0256183c43f84e504e61b1c3df8795091a1224249887510ee21f4310853510d21c0c11781b4821303bc07e80e3026e04d407087cd0a860b1c2818507096e12cc28288770e06043c43940fd827604d42aa82d902121ff407e83e10bf6242a07ec55505b217ec077867701fa1a94249812b026a04dc084886d09ce058408887030a0e09da088c0ef0cee03f43528493046e058409a8137021221b4273813b0ffa04ac2aa82d9022214e42fd81ae84ef14e411b813b0ffa06be3538165a2a21f5c33d411181de04d40848503096e12cc2828907120604d43e78543058e043e37886ef0ca2193408785a50ac9043e2a18555078e11bc62e40fd82c204d408480ef026e044408780fd0a06141c48385350e05058609a81090dee243a087c135021204dc43680ef0cee154416a848d09121244482890711fe14d4381810f0d4e05940b0868d0cae192c47a88f9023209dc04d822f05321e620b0c10f0d4e04d4088813b0ffa15cc2ca88dd0466022438a873b02c1059609a813b0ffa04dc43685550a9600c401c870f1201043e2aa82d9021d044609a813b0ffa155416c83e107be242c47f810f8b1e446a07ec0ef026a04dc084886d09ce04ec3fe86770256155416c87950ece14e43df873f21ae1f5c8a880fd1216446c2e7858f11ba23fc0e482330d7503f60778135026e042443684e702761ff433b80bb0aa20b542aa854b0bba0734087860f0d1e1a2c08c85730ace1c2c2d585ad12020c0c07e8905022223d411791710d7600c438788fe822304d409d87fd04320b3c2aa854b05b206bc1d0814305ea166a07ec135026e21b416782d9013a185c07e88f5006206bc09e814311ba08cc0b1410f826a04dc436850f121d042609d813701de037c3f786b911620f840e68135021e1c0c37a81090a1219dc05d812b02321ab42728c95193e177c64486af0d4a08dc24987690f2a1b043d8867e821f04dc07780df0aaa0b6408785fb1161043e08480ef01be150c09b82c70de218b408786a50222139445a411181de19dc2498237027604dc06f87ef07c2073437d81090a1204ac16782d902221da42bb8883023209bc13b91431135043e2a182c70de204ec09b80df0fde0f840e686fb0a1219dc16a813502560b3c16c81390dae14d445080c9115a029c1158b9b09122e7c2ef8c210d022e8c5f68118821304ec09b80ef01be1fbc33b8135056e0a7c0858107052e1c0c45086b90dae22c435283e1090503be0b2855505b2)) (q (ReplayFast.packedGroup 6 0x1ac50486d70e06144405b8621017629b4279848d013a1b2c3bf87bf006e00e43ca898308620f842e08a76816f04e442b823700d608cc4a482bb0aa20b543c88a77016e02ea079ca7b052e01ac3088a6d0c26282409c8857046e0a3c09d881f01e6260c01b81c50c1e0a3401980150b52154416a82cf0a960834224813d05ea065452885330e8d0a5e307813b103e03cc4c181c5016e29dc37b828d0272215c019855105aa04ac34786d90f22163c4a48a51046614cc15f428f8c1e04ec40f80f31306071405b8a770aa20b5452d828f00d61a3c3c8858f0a1a2522147c13b103e0f6c0798983006e0714307855105aa0b3c2a586130c222824536820d089204f4174910081e7183c09d881f0aa20b5416780bb01e607240e6894914ee1e44035861322ba2822079c0bb09e604ec40f8135121200542d485430aaa02dc53b85c114b60f6c01c80f30e121dec042837b00b2017414740f38276207c00a80bb016e29dc2e08a5b007204e442b82d5059e1cb48b88207141102de27986f7051a04ec40f813910ae04d44848033002a16a42a882d5025604dc05b83e100d61a3c36c857314ea1e8c3d28a3d0e9228ac079822b1292017c0c086d714a21c0c24885110f1d0a3e1a183cb14c90a3613e8a7a84531b2c1ed822884f707341f0883884ef0f844b58a74828b00cc12780150c3e183c2d48135026e04c43818135026e21b414f850902761fbc2a882d50272046433684e50d861ed43de87c3147a1b84316868d0ae629d40a288b0849f005430f860f006616a42a882d5027604d409b813901c2038c3f481310e061a64283829310fe09cc36287b50f7a1f0c51e86e10c5a1a342b98a75028a21ea10cc135026e233c06e892c835f03bc0be40f3846602240798a2a82fb154416a868d027604e40a2c591023b163c01340ef8aaa0b6434085fc80d700cc0358a78817700cc09a8137028901ae09a81370c5d017e0198135026e28a447c80df114100ce00a80330b42058400a80330b42150c163805f0c160f3a02fc2d5002a00cc30f8bdd17b20b3c16c82c7178a017c0358b8b08b605f2035c13700d62c7400a813b014a02ec028805303420e5c07740bb80021522055c02b06c9017e2a8854308f200540358b1d00be0e5c3d3406b823a00cc05585550a9600c41ce811b0c16181c00a861f0ab60b1c16782d505b22f145ee85510d1601ac5ec827b0aaa152c1ce8319043101ae5d785550a960e745ec82d5059e112c22b8bbd213e0c545e58a5516ca081c333806a815704745e080150066187c2a8854b015606bc30580bb088e0bf210cc63b17960cb42a040ab97b215442a582e105ce2ed4221837101561f520d7c033002a16843598543058e1bc401980150b42033208ec0150066187c2d082e5023a0d9400081af0d6603342a182c70de106be2a8854305aa04ec09a8137059e0b6416381390c16181c5d78bc517ba06bc0618b8b08fa085422d8a35114600e440c41af858e0b3c16a82d9178a2f6409a8139044e0314225817d95a22d9208ec015070a02ea08dc01501f7168435840cd8ade159205dc00d176902ae2178b64806704c40198bae81531b3c31e403397c200cc01a405b8b4600ac1c58364806b096c0c2403397c2096c019801500b600d458e839700bf2ed40088b6480b7062409d813700ae2c7401d8037115500ce5f0813b02fa2f8409d881f10661a544184015806604dc00a8189017604ec055805100562f043d78056806704dc05580bb002a062409d805100522d0c0158bc107622f5200ac0bb006602ac5e7813b01520da42cb802b00522f045a1836f176a0054066882b075a1e9c5de4015815604dc05d82cf05b2016c0d380a906d2165c0158bc1068a2f3c1b7837306d604f4018803300be2c0409d8139019a1fc43f280151039033605480bb06d2165c01580290a8615541e540158522142413880fb0f421c9c39691650236033400a40a9806602ac09d80a917c20474098817d82fa1a5c349882282fb208434c883e8263150c16386ee823b02ac5f080330276207c12d8bae81531ab40548543058e169407cc1610de102a605480ab06962f02054c18500be142434880bb006200cc0558137027604e414880a90fc2139c138813101f502a602f85090d2202ec0188033015603e435680a909ce09c407d84c50f0e1c9a054c2910a121a4416a813b026e0b1c08e84c50f161c3408d80a50152029c3f987ed0caa089a08ecbcf09ca16e207cc033015604dc09d811d02fa03e427287f882fb093c5d740f9823a017c284805f052200cc0558137179e2c042a1813b0256155416c82c701f245942fd8bd50fee06d43d585e10bc6047c3fd87650fda1bc424486550fe503e605580f900bd047602f82910a1202ec01880ab09ce09c407d872722ca03e607c811c80b702ec0188033015604dc02f813b00ae202440687eb06d20a44284805b09ce09c407d869102631c9c8b28787023a131407cc1b517a902ee01980ab179e04ec16785550a960b6458e81ab032602ec1cf866b101502ee09b80ab00660b6416781ab179e2c740c9813b1012203402d86910fd609c4273805f0a1204e43f182d506861694262878b0e6203e404d8807158e081a02dc13b17c21a5c40740338156017c5e7803301762f04098802b005a2c745a1819300b504c61b482c706ca) (ReplayFast.packedGroup 6 0x141c215805e813700e402e803300d6037c09a80e1121a155416c809b0d4e029e2c885fc8137183c035803300ba038406f8135121a046413e84e7002a16a436587bd147a1ed43e181370c3e04c4381866d0a0e00e409d87fd0aa20b5404d82b50dc218b434685730b2202142f9890a8137183c035803300ba038406f8135023209f427380150b521b2c3e081370c3e04c438186f5007204ac515809b0532017a04dc6f5026a04ac515829d029a23aa01cc05d006601ac06f813501c2243409c884909ce00542d4813711ba00e4307861f02621c0c08c866d04fa1b2c3dd8a450eda241431088f501362e1a01cc03300ba01ac0708139026a037c09d87fd039224343e780150b52154416a81370d161a3c2b38085014e022401b8039060624042df8565023218fc32186410c0e042436e80c9174d029e09a813b0ffa0b542a8868f010a15cc09c88490392152c38a8749148a1dc43d1876d0be62414485858f11fe124440d408587c20f7c485858f11fd01ae02e8033002a16a42a882d5027604dc04281450d1e01ac05386770fde02ec05b83e107be22c42c788a8816f04ec09b87ef1106072405b8086817704ec09b87ef11060724119813510da0b542a8868f0ae616a409582cf020a042c05d88b10df629d413d87a30f4a45e48a580cf02c604f40fb820d113502ee09d8139023902de09d81370fde220c0e482d50aa21a3c2b981390e921e8c2f9811d1161029e16a855100ba05143478573006604ec09a81370272038c43280a7023a21ea053c135027204dc019805d01c6210409d87e9039208cc00a85a907c229d43d187a50e92452c044800b02c501ae019805d010a0b542a881450d1e15cc00a85a900d6060405b813b026e19dc3f788b1014e22a205bc2d50aa201740a2868f0ae600cc00a85a9027604d409b813901c61fa4420887b10de029e0e683e114ea12443d187490eea02240068326810b04d409b86a501c621f2035c05d0aa20b5409b806b116605143c8406b80ba00cc2a882d5026a04dc071887d049e1e4202ec0330aa20b5409d8137010a22bc3fa805d039207344428219014e01ac3c8859101de1a32053c08500ba04dc09d87f5039222140e08895057604d443c8139108a124c05b80d3014e035205bc08500ba02ec09b813b0fea07144468015006622bc0e682190b8222f427782b90b521c748a280b70d910376082810d22da034a06ac14d1149034652280d280bb034409b8085115e00cc09a8879052204ec3fa80d50a4e02dc06e870300ba021c38880ed0f860c82076c0b7026e021445780bb04e61bdc09a8879052204e442280150b52154416a812b0e261d248a282bf0d8a08dc307868b00d5017606e86ad026a04dc01980d5016e021405d84eb119213bc218887902761fd400a85510a8615542a58059020a01745d388c5079a0f2c2a983850889037609b80850a860b1c06e88c505ae1bbc303811a81bb04dc04280bb01aa04d429388af04e61bdc0688879052204e4422813b0fea04ac02e811f114a1b5c03582370ce1035605d80d5016f1a442a182c7026a04dc01980bb010a02dc45740d5826e021445782730dee034409a8879052204e44228033002a16a42a882d502561b243da87bf0f821f0c515822b046e08bc452806b113a1b5c38185110dc21e54316848d0d6e1a2a068c137010a22bc09a8879052204e4422813b0fea00cc00a85a902560b6429b852f07b60f841ea8431043223142e080bb04de034436487c1145608cc11b888500d616441f340d18066150c09a8137058e1a4405bc695013b1bbc38140858066027405b80d104aa0212068c1350066027406e86f7126102de09d81350066027406e87ff002a150c09b82c7038a073418182190b7a034409a8033013a037405d86ad021209646154085826a00cc04e80dd04e212140958137010a14a42968489091a124c248892b124e01ac48985350da21c0c515866f0ae9021609a8033013a037424280150b5204dc042822b046e23ec03586d70e0602ec2f8866f0e161efc3da87c3016e142c495864b02fa12c410c40b7827604d4019809d01ba1ffc095879507c21b8410c862d02f9021609d81350066027406e87ff04e212140958707222e0afc51e91790a6602dc22e808501da1da407880d481db00cc04e80dd026a237c48980150b52155416c80ed0bde08642c985fc81db016409a8033013a037400a8543026e155416383b5123e0f2c1e685a3061a24ac285870301a303e43774085825602741389117016e28ac3e0813b026a00cc06e87ff002a16a42a182c7010a149c05d86c90d22043a05bc13b026a00cc04e80dd0ffe09c400a85a9026e0f6c1f084310432170405d8303006e05fa042c7070ed21c2407a8084813b04e442b80b700d6124c37c809d051a04ec40f8135121200cc09580f314ee07341f080ed01a1065630390e281e704e442b80b700d6124c04e80f3002a155416c8195035f15cc2fe41958b521eb453d40b7813a03cc146813b103e04e401980150b52154416a812b0db202dc587868f0ae609ec53b8791023902de01986d9013a03cc146813b103e04e442b8135121200542d4812b026e187c09887030dea06bc53b81cd01a228ac29687c10d9629ea04ec0f3051a04ec40f813910ae04d44848033002a16a40958137057a08ac11b822f00be))) (q (q (ReplayFast.packedGroup 6 0x10c67b680951ce910ae6ea80951c4d101679980951cd90f9e78780951cc10f866e880951c050f7e72780951bb10f6e79780951cd10f5e6f680951b9d0f56008800d19810f460098326879f003480443b7801a0eda1dcc0091c050ede0088ccc876b003c66643af999a025465f43998a4604921c4c0091c1d0e06005837d801e33121bdc37119f90dce0058d1086e3002c1b8426f802609ba1b8c0091bf90dae1b5800d001238aa1b5cd230022333a1adc35b001a0024719435b9a56004466b4345897e0cc612e89b2864f00340088cc28643109c1fc430d9dca0c2e0078de6860705a426142bb85763d5216bc0130a550afe8ac8f6c857b004c15dc00f1c1d0ae671582b51bcd0ade0d88038856b063c14a429f9e3609647e9429d89a20f3214bc08b003d0a5612c81848527097484e429186760bda147d0e11ef90a360078e3484fb003c721427b8026389213cc237003d09de000808b211601dc139c2af024909c6254813284df00446e8425588b20c2211ec013047902160428d82822b0454127cd83047b003c6a8423781b6129401142338732012a117c44b01a108ae18c844b016d046e015811b00960ee41b14229877e046a028c1370276014210dc495089108660ba8091067e008a109c2a10091046e1c0811a841b199c2b0420b842a07920fbc259213907b61b78b92839b0d9c315821283930a8c0ac41c58a7614f422441c18a8e153422441af8a32048a0d1cd751af60eac6b9419b847a036a0c0c461066202da0bfc1a3033601220bec25903cd059631585210799058e27a84fb06c9058604a8d48828b0c2c1d189b506cd04c626980e104360d9a095c4770629047e6cc836f1b3d047684d8d4c82370e24025411984ba079a08ac0130109044e26985e8821f3614086c00f1aa5042e0158668821305a41eb410786520a5207dc37d06c5017e1f1805e81f308ec27440f5870a16c2079c567022903c62d1863881df00b42b140ed812a1f7a071c02b0bd502d611e80b4815f159c05740e18b4a082a06fc193030503762d2811281ab127c32b40d3805a15ea068c571062d033e29084aa817715a488140b78ae20c5204ec2e1075d026e24c81ec81130a9c1db40878952112c20c408580223532035c2e321b9017e1f282f880bb137c29d84dc8077117c18440398ade08940ac40378342051a019c55906fe0be41f28362802b150c09a8137058e005401980370e061bbc37885a102c100de01c803300ba00dc0708135027204dc0718841046e124c09d87e90df200542d4812b0d32141c149887f09ca09cc36487bf0f821e5451583db07c20714438887b0b820c0a01bc05d006600ec06f8135026e005401b861f02621c0c28384e70c1e00e433b823709261be42d4855505b2017c08c81af0f59017e09a813b0ffa04ac48586a7013500ee09a81370066005401b861f02621c0c02e886d0a1204ec3f7860f007219dc11b84930df216a4095803b00be22c403582b9038a22242e088ab04520462035c137025619dc09d87ef026a21b4284805f11620a7c042866d00d5017e0e683e1010900ee01980b700b900de01c803300ba19dc11b84930df204ec0958137006e142406f87ef007622c40e683e1016e021201dc13700ba00cc01b80df0a1200e433b84930df200542a1813502560b1c05b80871106017c29c87950fae1efc0448889007622ac05d809d0231022605b81370b520b5416781190f2e457444d403b827604dc3f781c50076022205dc0b70b5204dc2e0826f0d92046202fc05d006600dc06f8137010e220c09d87ef07be22a42c9805e810f0054019805d026e00e433b823709261be42a18135058e0464043809d8d221a4c04e408781be04dc09d87ef025619dc28480b7010e0f6c45581190b8209bc0e485a900d61b2408380d10f7502de2728118810f0724042c0dd0a721f5c043406b827604dc3f785a9025614bc1ed88ab0b8209bc08c8a2b0f821b2201bc0390066017433b8237002a154409d8135026e152c3fe886d00d61c0c069866d07b60f84480890b0b820c0c3568279006e2ce4298839708922412035c13500d6237409d87fd0072017401980150a860b1c04283db07c2240448586f10dde16ec0b040858cee04d409d87fd039204dc43684e7046e124c37c85a9025605943e085390972033a035c1350f9e04ec3fe8033002a04dc2aa82d900d61a9c0e283030b8224041ed80d3017617f2035c05d026a04dc43684e702761ff401c80330cee08dc24986f9002a16a4095806b0e06141c04288ff016e19b406983db07c20f54480890b120617041358303023223ac13c86c9053a308a069c03300ba04d409b87030cda141c43684e7007219dc24986f9002a16a409587950f7e033e3858118816f04d409d87fd025615cc2c980ce810b0f7c042406b80ba04d409b886d09ce1f3c09d87fd007200cc33b823709261be400a85a9025601ac05b85730176033e13b890a8177150c16385890de2065437740b7826a04dc436813b0ffa155416c80b70bfa242a05bc12b01370f84042c1650a7101ae09a805d002a150c1638503120e1bc4377864d01f5017e2aa82d90bf900e602e8033002a16a42a882d5027604d40958137027201ac06f84e701c21ff4424890d0072026c0c0868f0f2223fc2b9808512161a9c24886fb14ea1e8c29987950456) (ReplayFast.packedGroup 6 0x15b4130431d96de003c13a8be8826b09d418e4129827604dc09a86b30d4e04a459246a7826a1a9a359c13501821aca09ac6b7026a030609d813701811ade006813b026e04a40088b168d671a9c59246af831a0a52352c6a5001a1a9e0048b6e8d4b04d45924051800601422c6c13b027200842c6801e8d33003c58b469780122da234ac18d0309030606080568d032cf40078b468b7f2dd40078bf28b130e1417c41a78ad6436a060c275018106960d28c470b12314a0d2c3ad07663192060c2cf05b2069c0d285bf04ca0b8400a85a10a861594060855505b20cf42fe86708b130eac1d88b4e8a8700542a1854b0c16135c349426584ca162200ac5430a96136c00a45bf808e0b6416781a7034a0e5c2c4cbe9001e2dba132c0130b11011e02381358022003458b4015802a0b3c1638264808f09d402382cf05b2069c1c58680808f0ba41b485550a960d0c1cd839d034216fc023869500261a5c2a1813b026a15541e380768d270b3c16386928d2b0b8c035800705e21a540098bf88d2b0b3c16386948d2f30140da8b468d2b103c349c26300291a060098bf28cfb460c33e467f89f6111a04ec09d0d19128625080da8cf716848bd467782da06ec0aa44a18936128420a419b8942066a155c25f04b63b8a091c2ab018e048a1a5c6751e3a0d2c81f46758cea412c2608f1e8ceb12f425d8f2a8ce315642e1466f83b20692336c413082218244ef463f844e15bc0aa43f587ea18fa335c177028d12be0eb84ae842708e41094669844a055a32fc65f1dee3bac25d8ee88cbf43ec26084bf1f15195e27b834f09b5194e12180c28ca31514240439980ea0e6403c464d87ea17f2321c7570f95190627e91268c7f077c04941d585520754024463d89461a2231dc6030c52188c25182450d1918e6302843d082907362ad855906ca105c20c84fb092a0732317c4f5092a144c02545fb8bf6444a309c3f10b851846315913906cd180613f820280cf019c1c1806106cd17ee17e8067082d17e628a804a8be70e1c17c45f18ad215b47d543c58c160f12285c2e50a1504c62d281308227182c089410985a604222d5c56f0b5511962b6846486e300341b840f58b4603d22f7c2e3210114b6172852c85030a0413145eb866a16722f1c56b017643e419a81750a36167424c847c8bc30b942b585d78b4a44922dcc56b0b71173e107908c8b1300445b440d3805a034a2bdc2e522e915de1e0831685e300442c4857b0aee0bc46f58df708ae41cc6f945898b1215ec2bb82f1002237ac6f98def0b5b0eac3394589800a16242d682f10aee15ec2c485a1002237ac6f981ed1be115ee1788201002237a22bbc01105e200142c485a5080e37dc10082ef1bd10bc600882f1002215ec00285890b4a101c2bb82ef1c3d0bc62bb82f11c2515de0088aab0b1215dc2d285a105e2380415a8e448aef15dc17780130b122aac00284071c15171e10781528aef08042bb45bd8ab220a22ddc5a5000a101a0a7c5df029e15f22dcc17502ad16c62b5904e8b5b159c87445898b1216b40088df88b5b16240088de50b12004c0088de30613096c54c42ef88ae0c2417783fc82cf05240a58167085116ae11181bd02b108de11b82968b3306843d445898b1216640088e208b3316240098011155638322cbc4a900b516262bd8589002600446fd894308ae15d470f4589802616242cac42508a9162612e84bf1132113c555856f1c1516060088e108af708040088e11040200442bbc013155637fa2bac56f105115ce30086810c45142628481e682d715ac0b540cd8c0203322b1c45920e50bc625e82f107fd15861d589dc869712fc82342f185e20d2a2a9c6010d0213722a4c0110ae21522130c55b0c3e1aac13082c50e71152600988291bf5150615986f08a770e2c2e34539802215c43a9844f0026378a29bc1890b8d143e287861e8a6b029404b44dd8ada13720cac005032901ce2b680728403004c100453384be263226fc4df0cb114c62198598840315c40088829040114be2d283668a5b1694874452b866a05d40aa859b00460fd4219452989820d2a293c0bf02ad13fe27f801689bb197c32c84dd062d14867ad8eeb0a2315c4227450f8d520e9e15386f08403378c2278dfa839708040a5412d8c52188c095c2450395046e2d2811a80e704ac01c8073025a148c1d3450d842a1792285c5a513b514260f5862881071ea43a781cf0105141e6eb80951c6d141673180951e3d140e0fa8f8483f307e45b94073825a04ac039803889e70ac416d44ef9cd6025479844779ca202546ed412b844a11dc0958157003a0322276c27f040d13ae0c98d0c89d309642434233872208ca273cacb22510f16025806f087610421dec3c5077a012a23ac475078a0c5a272c00d195508a61fb815e823708a426884cb023508a61b3822906c9119623283a586660c521b6c66708b61582069c3a50782034c1b6444f84b2113a262c367098a0d8a227c295089e061a26fc65f09bb0ab416d44c5869e09a403380d08973119418a436d86da0d9a241c011090512de74280951f8d12ce74780951fe912c6008837a8957004477242538bf2094c0ef81dd0045129674980951ff1124e74480951fc9124611f868e891b003c70e4489801e3752242ceff012a397a241ce15012a374a22ec00f1c49112677580951cb9)) (q (ReplayFast.packedGroup 6 0x1ac43558517055a1afa0eac27f0542075411d863e82df0fb42d08603019605bc355827f042617d4130416f848a0ab4324858f02de1bc2067c499019e1bb43238732819f13dc289804a80071bbc3018623048a43cc2d085c50112000c23d823280070b8c17283ed0b42180c067847f0d56000c28a83c68007000c03e807703a61a7223fc2e509ee0b9c28b84d6819f000c376861f019e09fc153807d00ee074c024447b85ce0b8c23f849908f6191c3764233a1e616842e283ed0c06188c27182330ae61a1428784f7009508ce25386030c4643cc2d085c507da022417182e1094608ca253d0f30b4217141f686f48947128c1a04233804600941fa84a70465138e044855d21e616842e283ed0c06188c377824509c614f42c286630d19138e2d085c50c06188c37782450b2217d40a384e30a2e180435544e38dda187c37584e28113168430180890ac9161629e8610811316842e286030c46161405386b10d561914044459b89ee145487e40a78dde180c311827f048a029c10141619ac200440b040a7a1e6180c31185a10b8a0fb4053814684c317f4162826281131684044826082df1684301816f0a2e1aac13f90de82df14f4376861f0dce084c2e985f502de166a10fc223043e0122386c5a509a60d7a385ccaf0326362a384cced1a6e344c0fb8cfe8e0f0e142c4849d05f91c0e04083148c9f11bc1df856d0c9e0c52380c375064516ce2ef85b28dff182420c46fd9422441c19e914917f605ec02680270df7090c60546d9836e1b621ccc02901160e6237cc3f305f11bde2b8815483fb05ec19e81fc84e7041c17e41a58b460e140d2426585f243cc13285c280f301dc13980788c9b00042a841c98aba0a840e446118dce184434641df83be193237ac1dd0bf9092e253824b0d19108e70a8e1d0846383a379c4bb0d3d16be1b485ae8c7b0dfc02545e78c7a179c344419b8b4a0ea42f990bd07ca066a377c6030c511bb630185a10d51054609b802d068e0eec0a846e5805a04c2371c469040b10e4025405580a6081402a439183420e4487946e187760d8a063c09508c6036406346df80560e1c1b245278ae2149c05b46dd89f6012a2e7c5cf0d850aa62ad82a88db713048494121875a048236cc3b322291b5e18e866b00911b5611382c1040d1b466d78db31b5608a46d646cd87624452365cec71d6a057c762404182ea0102216c56d08de106420a83170c6e145427a842d0095046e015811a842709fc10943378a2a0f8c02540818a36020205dd111220e1e9c05d849509f6146c19b804a865b0cb42b4846f06291b2601581308d830e1c3d3419b8b4a0d1c17a84d106c901062b5815505c20cf48838a110336008c1f7800700ca010436046c78376054a362c05b123614541c5858900be0bf424e8a670095160e33385828d8715c40ab42fb84d202dc1f182fa88cf1694301806a87f73c740158cec81870fec11082af01850e9623383a48c87134c20b423b83ba08ec02440a783ba029a2dfc5a50b7d085e3708643042d0b3616082cd037d073e89181cf058206fa360c1d301251af628a83ca8b2707c40fa8ef285e707742c982f28b1f163c54146bb84b6407235cc4fb0d6f0fac02542898052289c14480528d671a9c7c0819319fd1a9e0c7818d1a651a96304846b08311a7613f82a30091185e0f383ff0c2e1a72262c571055305540ab8149028e0aa4262469982a203c402785888d2f10d40254693809e0d92340c38701f5193e251862f87ca012a308c2d30bf9049e1cb82fc8247048c09345fb83ea37f22fcce070326330a2e4c25904b63bda2e0c00f1bf116fe26583648b1b004c7e545678ace347c12c8cf88acf097c12d8ce88aab05b40b88048866f0f8c19b82f88aa318142a5c43d0029150e173860b21c514de79b825b1dfd13fe2d280d2802b005420a44f1800201e2271c27f0091005600a85fa898b005427f41d5802a0752214c0150c21073600a81cc879300543174213802a084a033c01500cd059e00a8166846700541194083802a020a1e2c01509890ef600a83c4873700541de411b802a046a098c015026105fe00a817e868f0054327410b802a042a18ec0150851066600a81988623005427142fb802a0bea083c015020d03ee00a80fa802f005400b4081802a0202037c01500dd018600a8060809f0054027430f802a44e2025c0150095012600a804885b30ca416ac37f05f10b3e00a802d062218bc1b342c78b8609d62e4826583b60bca0cdc5b922ee02c40cd41fd828e052417c91130b82166c2cf8567093e1884122868a834b0ecc0db865b0306177429b4137805a03d2076c015012a0cbc2388311062a156c09b911301da02cc1f184350bf104ee17080cc827316842034137861e0be209ac5a50592134c00083668253182c20840fd87562572060c3850b46170a028c46f01a1011e20482fc802b005409d81370272011c1e480c106d209d402881fd01fa00a43408693095206941a340fd808e005409b813b079203041cb813480a309d400a81370276011c1e485be808f09d4023800b0d31011e16a82cf05b20b1c34b8b20802b0054094831d008e15542a5805101fa0e82028c01502520e2c3524015859e152c2aa8129073a0c7416382630aa204ec09c80210a86011c028839b002a16842c6834105aa099427890e3040e) (q (ReplayFast.packedGroup 6 0x1a5e27d86968d8f01bc09445ed8ab61afc2f6868c8d7f156c31146b99c8237a412e8e108d6f1adc12c825f1fc51ade77d825b1e55167e80b8285850a06aa209c43d0c0a10420e2c419082618140e244ed82960c04276449583b6167a102c49504091aa682c90510d6a4152230c46908c218f4354832905f11aa623484610c7a1b8c17e431385b210bc1af4233832608ca150c02d00f20a84189469d8c0a04b2349c43d02ba0e5435b9112819f1aa406786b08c5f18f421c870d0c5e0be2342c3cd0e19019e326815d00ce447a31ec3830c791a0e7e986cf1f99144e289851b06bd19fe01686e08cfb4414025466f887a000a32bc3390095193e1c991048c93182c025806f08da1062322c41b0029190e12f89988c7f1774877463b83260a52217c4cd085d0a7e14f844784be096c77c428981160a220a8c02d070a1c1c07882fd14ce054422345838b0608ac46b45d79a16063c6a1450fa22619fc17c44bb8a1e3c2c77f84bb1df904fe09f81e68b37051c0c480348aa7058c24e804a864b004c69041d3801e3322032c025003e01940e9871a859b115c4a1416d82da1b1a151c3ad143d08b6116867c84c70a8c1668262809b013419245218aaa0552247c2e5091d102684b8052821714842cd8559000200cc08585f3070e0ea43008692821710242eb833d021510262b58e0482171024889841b0216154c2b5856f095a3eaa2c2c5851bfd187e6fd8613801233ea300c001217a17cc1d485f182c612742e9c3c300951026290859b081215ac7cc459b8ad63dba204c5590002166c85e838708120d922cdc56b0b35154e2b58f7e8a4315ac56044dd8022382a1a8c2f11eb5042e1a885d3021608042188f5522623b921a8c10b0ba617c41a8852109ba08047bb44dd8a1611bc2a982011eaa3b946fe91371ee90d4608582011edd042e2e9800501763e6408585f11f56142c304846f0aca137418b8351220a193a085c0bb0ba63e6404a8e7d1dda3d74085850b1f5a17e612e9134821702ec70285590216175e0048d048ba7175c05d85d31dd9175e2e982f11dc9174e17885d30bf23dd47b78f730ad2175c7bc86010782360c308c25f090d180617885690bae3de418b85fb8896250a2fcd0cf0ba60bc42fc8f751ede15a42eb84551ef1175e00285d68bf302ec2fc80bb0ba63ea40cd859a8beb169455945d38ba617ec05d85f48bf70bc47aa82f10bf517e622a8fac8beb38140fa8f5c8ba70bc42e98f55226e37f22e9c0bb1eba02ec08c8fad0b4a042c2cdcd05001238122c8c32b08c20c522c7c25f136516160048cfe8ae7003c7084547801e37922a2c00f1c4112e619584b88a83003c6a74525801e394a28ac00f1c35143e2878ffd09823f92287c4bd097e3fc2281ce1b0012347227cc667038d139e162822689c7079410784d782b2055c0d8815b09ce4452258c00f1c95129e0078ddc80d307cc0f2820f16fe01a2251c18f0069122e0c790c288ff064c380447b803601e223ac00f1c61110e0078e32885f131c02544238c4a18a424f85d2853315c4040d0a5065e0a6404083128533017c86642178532085a20fc571091509863078260833700ac0cd441d84721b52167c3c1059d0e362d0838c85030a8c14044038c16190a1f6c0050ac90cde27b83368793127435c43a78a4a15021cec56d08e90e36301850e869f0e5c0d0834e86af107c37b434f828e0be417985ca85ab145432b42b384b2061a156c70b031a063c65b42a59f5e3e3c1d58f8083ab003c25841b383aa06cc1e442a1892e0fcc02542618846109c2178fc68497191c24041b3892a100c0d982d508850756201912081ff07547ef80ff1ead09160078e588467063c68141d98bf206340c78cce83af004c80841d583aa07c40f98e3c83ab140c6ff416f86720e3417c41359ce6003c6e940a7801e387a044c06f025d000e30185a10dde000c31182450112076c05381d5019a17f42a6868c82570ac415186aa819f14741d340898c06168404481d521c9032635885170d55024e1518016811316842e186ef00060a143018623048a08cc346824b0c76153406480890256033c1c5809321da009a049c1d90126012401682b300f904ae119863b0dde180c31182450d1a16842e1812b0d620d3c067c6ef00060a143018623048a444c06782a08257032430186230dde0914119868d0a7a0e9a064c6030c461bbc12282330d1a15342a2863b0b42170c00186ed02de03241a7859b223e0e72064c6030c46000c119863b0496075c30186ef0c46091400185a10b8608cc095868d0d561bb431d816f04960754142804904260a940649113054204d41ab8097000d075e0eb81d9004d08ce2d080cd03ab000c30186230b420b9417182e105ce029c11981d504c10a862a2854d073909862d086b10d56145c26b854709ee170c11dc1db0bf908ce25183eb0c25075605386030dde188c12280030b4205bc87681d50b86076c20e41d5848a05bc87682e705c20b9414281d50dda0a9c0cc866f0045075627b84d70a7e0e720b7c285019f068410140a78dde000c3018623048a1e2431940898562005a001c6030c46168487985c507da022417282e70006033c29282b3014e1ac427c804b0d061ce2067c6ed09ee146426b40038c06188c87985a10b8a0fb404482e305ce033c002855d0dde09140b7800303aa) (ReplayFast.packedGroup 6 0x67e2198069033e15642b78f2901ca3c8c0098f0d001607e4676444984da067c2bc426d861e10cc0cf8eed1dce16b477280c71dd601a42b78ef508660eac3388319095a2b141a441fb801605c20fcc39704c905c60b88d76838f12a456340c780d215bc0fd80c70a6e10cc03481fb018e15c41fb81c7012a1ae423682150ddd071e2198069033e112406380130ae20c2c31c826d0ab619146f481f91e4d031e22481fb033e01a42198ef71dea3b8c2b88ee71de20eac04c8e5d0b5a3b9438a8de31de600f42c9866715ba031c0e34449833e1d42214c00f1bee464c1eb41fb833e01a421981fb089215bc00985790852025417f83f708da152c2c885d18e221a8464c86ee8b23025433786e28a970f9c3908f1888db1bb47844429885209b42ad854a88533c541d5834d095204bc2258a8f085235c2224c1fb082f0c3c389435d812a1922187c57100d109b6005855b0aba00548b1841b0d5a09b48408cc103f233d2136cd4b03f235f20fdc19f00d210cc77685711dce07ec2b78ef483f70fdc2ad86351de20eac8c9834d1cba1124254812f082e112c23690ab06363b940b78204833f15ac0344171a10233ba09dc491033e0c3a063c44b018d01a60fd80690daa078c2e0406983f60d740b886e70c0e1bdc034813b008210cc136818f146206c437085911e4a27c41d183ad0346002c8458cf28b2306c40e185d106ea158c6b9859119d91b867358e6703861c046af859119b109b67918e690ac63d0a09dc433065e4294136826880d31b5437381710c0e1bdc0fd835d00821b84797813b00d23cca09dc6070dee3cbc0c7813b1e62430c6bb809721061bf2370c4330dc21c742bc818f21861c04191800f06d233046a5910504111b8630386f70dfd1b562a381fb9dc607ec77b82f584b61794108c211030d07ee1ae8e5d08661b9c0b881fb1dd61c3c773845920e63bc20fdc6070dee3bbc17a8ee71de20eac0e180ad03f635b40d88ce70b2316ac1cc42f5865a0bd21aec1710dce10cc1f7859106ba1c1c01c435d80e63bdc7758ee706ba0eac778459180e600e40d886070dee164451886fe8b233b9c77780ad1de105c637081711dea14de7848f5303c7096c09f41718daa1b8421986e702e21c3c3768bf70e3d05c637086d508661bac38786ed02e2164412d913503c639b20b8c6e108661b5437587230e1e1bb40b88e650a6e44d20b8c6e708661bb4302843d223e1c3412d84c302e22a0c311472380821b9a386ce710e5637e2383c1b1001e1c8c2e046eb9dc63bdc2868e5c8dab10cc37086e70daa3d4c08886d50dc23bd479a870d0e0e3d3a36ac6eb0dc21b542e0872703c61c42393cf070e0f17042a381e383e6096c038821103c51b567718ef71de60aac0c381b102b2083c36a46eb8dc21c3c21987070dd6170412b84570e251c5604a86388dd71c1c375870d8dce181404a854a8e0f1c3c2198ee70e0e1b9c05282e11dd611243944707952a3bc2370c6e708661c1c38786e10e2a0b8431a8ee316d63bcc6f18593084e2dcc0208eec8e0f1b9c21987070e311b8e37186e10c6a1c9c386872b83e2082a383c60b0dee1b8438386348e531934003472781ca39a2392c08f1e851b8e3718f088e4701140c3422f86ba08bc12b413f827e0612239c9670b710fbe23983ee8e43464c78a471f9cc61adc89a46ad99ee42046bf45eb82ea17aa2c8cf0b1ea23264738414f8836444c18c814e86b30d6420d909705f90eee1d5835c815b0eac056427f84fe1ab217ac6dd08de18242c883150c6e0c5c248806f05ea44141dd471d801e37ca38dc319211d1c663758eea8e2b2fdc3894111822239541ac4713801e37a2388c00f1be91a760058cec8c7310f434e86388e1f0204373470d81ca37c2385c00b19ed1c1e07286ff801e37c237ec00b19dd1b7636e83368def0b8487146e78dce0c3237ac45704ad1bbe00783d68d731bb40f281e903e21ae41eb91931be51bb677d8e5f23263c12375c00f1bd91b9e0098b8e8dc7039478146e19dea1a860078df68c6b039477742fb85f60be230ec39716c5153e37b86c30362083c2ed80a9045f0e8c117451782b61bdc36181b1041e1c92287c54f0d6a0da430e44e1804a036428743ef8ade182417380950316089437f86630aca145c35084e0874f2fec88386fb02f6284419e81fd0dfa19e434b83ef004d031e04a820f018e032c3448a170c6a0e9c510443388661b8455681eb03ca3bf2370c20f086605a43d4882502a5024e0b487a90126054a19bc41302ba164419b83168dbb11bc21e869c88673ba40078dea885b1824216428b83520a2a079c155086603ca36acadd1bc519f622b88d68ce31b4c77844cb89a2132c88986578676195a32cc15d06d22e4a0b6ca8902da1554003804902a6090c03244298aba3b94005908119d50e8630583a1073e10d42d284290bd10f8e1f186dc8a9b338c69a845f1a8d036e2a680da8ba7063c0c68d1a8a470e5c104412386760caa062c1230189124632c84910cc5144e21f90bc84eb09d433843f187e216221ddc3e5061d0cae1dd85d28627180454442f785ee0c4a03ac0750a460f1a194c439085e012c1b2851300021062148c43505210bde21a832b05ed0c4e19482d906260efc33e432988c2156417e843508720be4194804b077e0c5a17ac6090ada0f8c20882f50e05))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac054818102e615a2054c06b010a15a488e85b90d0e05aa035c06b0ae20214054802d0782034c2bb82690abe112c23482a1098e0d841e4812d040240ec74f80d11f9902a603580a91f9a01ac042801302ae3d82068d02d041a40e2054c06b0ae202a42278e6a8153021403580a9020e418c7a5903b20da173c4ae83a3001a03441348d4708d200a423d410780d602a408341578ae205a43a7815701f205ae0de8226820f085489885e51e9902a62b882e30c1602a487181071e9604d612c8302820f113c392843281531444063406b853204d4054806b010a15c408385a301a5041e3a980c6815301ac08385710a5605ac7858f091e023c0c2a784d702b6083c894822b015105ae083806b0ae205ac17a8f5282d744d4100829e820f01ac2b8860b02d6041c19b86f70dba39b472f8e671b9e138c7344337820e04d603582011cc1041e035816b066e182c2b881070dee031c09a84c505f63c04781853382b62b7a09ac5710dba031c26282fb02b60c6409a85331e7e44a47a34533842a14cc56e8f3c8a6744a42c18f44820f01ac083853282d70cdc0b580c68a67080477c410780d6041c1008f18820f041c0a6c21503ca07ac5564107866e031a035c107029a01ac2888e891d2a14cc74b4211842207a20a6c10700d615c430585db01761bdc36e844f1d123a547468e8f1d26175407284d7029a1312271c1f509c5176e083806b0a22080474241078ae2021401683c1020e15dc23480791052022c0ea406b85321d4c196806b2262176c035913100263f4c2998fc48bb73d9c2998f5880d71d4c305806b0b4215c410086890bb517be2f781d48d1344c47e280e51f95176e2278fd08b1f003467145498a92176c8179115206915268189115206d1186143820685ef384c0048d14810b1d4c042410788c20bdc05b80d1077e041a272c0610591021614c808489bb123c0ea44b983e23552244c00f1c9911d60058d1e823307c408c4429801e35720e2c1f11c5d021604281c487a3004c1b942bb802636d2042c115010a0aec87b820107a10fa689a832c87a30a7c24342bb80260aec18643cf8026110a1b8c25b090d021604281d4866f1694305806a810b10a406380850a220b5c7e243178982163a02ac3e900a9021614c80850a920214707800f0ea63d52042c753010909be1378316865b11d400984dc810b02141a1851102e10c5e2448e748577096424391911ee504ee6c080131b2902161a180850ada11bc09d831707461d4c1a180c7057625742218f788577004c008895d1c1904ee304846f0ada0cb419b84b90c6e04ec18b41c585ae0aea042c085068607120eac1d507a20dc466340858ea60212074c0e9047b32cc0048d5081d300442724085853203a404280e904790e261e783891a2104d66f88def225237ca074c75301d204d434484711d051a260078de1001e377c0078343018e0974260898d1bb503a607482990eb20d0c0098fcd1fa6184406340e985321a240748f7900223832344c013001e38cc074c343018e041412e84c101d111d623a8f768b0708542c144af829212bc0a545d58ae205640aa820f02b6160a238c57105e90f2e36785d4838b15c489e84710c6e02541e586bd01da0712317c4350c5d0ca621a832882e705cc3444593812a164a125c499049514ae2b5852a8cd30e0c17e45eb85ce281225cc56d097113d62b78668836713d40d942658b4209922b4c5690bd514ce26085328d170bcc1ab445b890e3dca0b9c68b22de05cc36140a388b6028c1fe46ed85fa190402946eb80263f32373c00f19a11b8e8408d1280eb017c03a46e188b21c6c12a41f98b4207e231fc08b04f117662ec8369031218fa36acfd7012a3a1a35cc00f2112386a356c00f1c911a860048d2c8d0b004c7e1467f99a607dc6624671a102331a327c00b1a29192622b8a928c8b115c22c8ea08bbb16842e285dd0bb118e62d0800314aa170a31ac5a10c0604aa2c9c60b02de193c00a843506b909ee12c813e840b003c13d40618c16134c2d2800101c20d9c10283830822018488943e180220f82214c60b0b2610a2027c04f0be50a9e15385e88c0f002c68946018b4a0c4a193c32706f517c668385ad8012381a2c9c56d0a59164668480091c11051622b81448217042c2bd43b98772340a2bcc00d19f50c4e1d4805f062512d62d283870156134401585bf09690e86005800f19550816305837f09f60e14269820500020e82102c4d3059208142a5c51d0bd114de1c3867f0c0112d632b85f283a7002c0e9446d8cae0be2228c46d08a20e1c1d4804f015511b60158451217a0ea401985f08853134c2d2811b022614f4153406780ce104a153c6f1054e1ac21dac3e309021b1a059c0b30d090c9600583b4861f002c192426d801634da0cfc19f082e10cc0b8826d077617020cfc43302e2031c034819f061e3cac33a86b71319105e063871883f715bc7a5419f8ade15c47944171833e05c4034843308da105c21482f103f615bc5fb86a083f72a540fd44298ade10a220bc41708db05c406380691dd60bc42b8856f1dca3b9c5fb8ef4889315c4792417182e2067e38e8ef082e309b42198449061e01a40cf81710b5a2a540fd91630ade35fc544870a83f715bc78c417188661124136830f033e031c034855d02e23c3c8b181fa82e30eac26a84b502e1) (ReplayFast.packedGroup 6 0x44dc7d880e51f79034e89b8fbe80e301c402f80d31cf210cc12c9135089e15bc7ca40d3812a2ad43268f9301a610ca038c07101ba017c7c5812307563e2c0cf82590692061c0f4829506d206c4107818905f2054c17990ee81e30e5c014808b05121bb2038c05f00e20eac076c9dd033d01c606e805f05c201c47c980ed027204ca076cf9704b603c2038c0dd00be01c430185a11c02069c0fc80ec80e3037402f8f9700e23e540a78e7908b2187407b414f9f2e048612d91970071037602f80dd1b1a3e2a06ec12101ba017c0a7805f05fe05620a7cd8d1f2601040aa8f8d0ade177c7ca81910cce0db40ad857d1cf20c64270412181ba017c0a78f8b1f3601047cc83ab02420394056847f0692361c7d081b11a060da42d5856f051214820a7c0dd00be0bfc0a781599f1e0a944ee8eee829f180c02081550ade053c83784bd033d053e7c68f95029e12b20aac44f02e104ce5fb8f9481bb017c2d380dd024704cc7c540dd81ba048c7cb81338756197c1a640dd80820b8406680dd1f163e6c7d18f991f420eac2ef83ca81bb03747cb90c11f81048e1dd825b1f2603c684d8e0081bb01c41dd8f9480e3096c32f898c80bf017c7b080711f5e168c07880dd1f760aac10f855b042103c602f8f6100e23ebc1708f9d01ea3ee409c805f1ec201c47d78f9d01ea3ee42b782f51f7501c603880f11f7616942698e091de2019c12c909b1f6d03c612d8071024603c47db4123887a42f42c8407180e23edc0918fbb0b4a3bc412c821107a61144684412384b603c684d8e0880e301c40cd8d0903260a5477840719f3a3eec12d83d31a1242f420d84551de1017e170805f070a01c409180f10606011c0034123805a06946c0407180be047403840dd870a168c30580dd065214fc317411d870a168c020816f043e0a4417c842f0ab603041af82f304d6055207ac457054101c602f86c505c201c409c83b9062a0e142bd82fd08360dea038c07100be0c54170811d062a15ec0d28d8f1ada03d412c84bf0c2d01c602f83850b4601c42f085c321e60fc411d407180be0b8418a8071023b07bc003407180be0b842d180cd062a001c07a82e305b5017e02f8071023a10f485e85f0823b3e6c2d68d07033642f47da841b08aa3bba085c02d065614ba055c43f08820d1c19584d10a5d01c6020805f04aa0474038819b0a2642f42f9841b08820c6405583ff0952205407140ab9f323e8c0ac91290bca0cac0ad820f081901c617080710b4a17d430180cd026602ac091819307a60934085802d0b4a0c8c1b485bf019211b2091c02d1a1a115c2568401083612a40914071846608b412d83d319861b8466d807119ce06c425f82cd00720afa119cd03073a3e8a08ec64d087a42f4138843d217a0474116cd0f0c763bda08ec43d0c0a096c284405f84aa047402f8f9b045a01047d2422d9f620b841168fb50b4a101c7d9865d1c0d08b617a856f1f66115c27c405f8082017a0accfa306e2361a099ceeb04660a52055c0ab1b1234140c990c28157177c19b82ad052a35b202fc11d04aa0b8417f83450b4a04cc1c383a90156017c189829c82670ec40ac825104b23bac6f185a503ea2b7456884270cba0c84226861b080e08b427581328763342c0c982951de50d1601e811d04aa0ec41de83451c1a44dc77b434584b6426c70183451bc50ef67df8f9f1de642f420d8454876306a41d8815904a6096c7d68e0d1a1e177c0fa819312f1047612a811d1f62381c89b8eee823b010408e4159a13607640c2411d84aa0564015838701c207441de83c904b60dc408e43c99f5a1b646c943bd9f7e0dc46c741d1870e15ec02382f9072a42f4071849d0655056612a815903b20a546f1415982b201841de4159877a1694272860b09a61b9406785e90ade195437481d102b10ef61d885c921350ec66858fbf073b064c01a412385fa444c2978383024509c6030813084ab01046fd8f5f1eba09c430f83870be642f40ae831908363d6c8948255095a056c73984f51ec909c67b1861300560e1c1ce8f670b4a038405582711eb50e761c38f5d0bbe0e6c0c48337144e36021cdc6b50b6908261c390bd088208221bdc1a5095a36421b0c3b3143d0cde1d9865a862b0004181c1510d3103d62d180f5005a06946c942e3805a1b3c0d286431ad907be0168f9d034a361a099c1330646430c254836903de364216dcef51f42382c25f825f057f0ffc20d90b9217a3432044c43501110a86313858881eb0e1407880f509b2058c17e428b891e0dea115c2e72102075210fc38502de0ca417e40d1884e0342106c00b001e332a100c32f05f2444c20d83690bfd0606034819f089105ce0cf8f3082d70ec486185d90691055e0c690c2820f44442dc864b0ad102163a98571010a01a2068c1f516e5021614c8511010a034207bce0101db002468040d3a26e3802042c2990402034c028808481a7107c555853900a20afa042c41f1f8d01ae81c8e9f193240ea028c753010a014407680950bdd0146035846f222201ac042805108ca0e6c304856d05c61594216800108de15dc18a8637073a16ac33b87530d16034c16580f709be0b6c2d3868f0cc610ec336862905aa18cc2e540f78c12168436383bd09fa0f8c01e849101ee1a8c14540d3843e155436140d19c2600447e240a984b60964738406b8532)) (q (ReplayFast.packedGroup 6 0x155c711416b823205ac178827b1f8a3f3407e8fd282d70464178830a82b303c408c82f1008a3da2078c0f102d6038c092815908aa106c17e83690a520a320acc0f10e260492078c16b024a056413d84bf0d72097c07181231a2a0f740788fe882b3038c03484330ade05620b5c0e3024a05ac10c415580161b9a071c12502320bc4002815501c60a7c0f18ef91f9a12fc4c68fd10ade04842d187611f9e0ffc2138e0e82430f747e540e382aa048408c8537217a15642af841b0456038c22a8efa81c742f420d8455217a106c2568f090dc20ffc1fe8e5f0952112c01c822501c613cc331422b8242055409290bd083611540a8825b0456155c6f8422b856a096c84e85f3217a127420d800f07fe37d425484410656038a0aac12502320554178844282ab04840928151217a106c0aa8fe3200e12b4806818f0dc23a5c46d803882ab046409085370ab2049422785c08243049408c82f1045604841b9815505e2002c6758d2900be3492090c22b024a054409085d300161cd4674412182a208ac09282330016048467686a7052904862b781210dc2113c66c423384461b9c0078cc100be3352115c125031b11d40c6800f19ad06360c6822a845b003c72d422b852a1702111c25b0d2908660cf8f4c830301147be4125808a034a08cc1190af6021208cc1250232034c2b7800f1c820bd47084119824a0a3c2bd81250432046471d8e3f1c2238d4367825b0de5046610c857b024a034c0c0834b02460ffc21281191f862a246894219824a0846069816f801e3902092c57b024a01142b7806902d605bc13d81c9801e03f470d416f8ade003c17a8e1282d709ec2a241258af604940b9805d008a09f4292825f098205ac07e81231a7d05ae840802901161f4c20481c902dd04962bd8045024a0564324816b077609120b5c4bd211241b20acc19f1e961bd47a64125886612c416684888247063439a40d380ce3e0a040c5b902ea4474091823f067e14c203eced7042a41aa033c04502b2014457b815900a2011403e8d851eae37fc040804500a2019c0b58f7a80cf01442d284d300ce3b9c89b8f8480fb05640288045010237fc7ab8af7008a01440fc8f7b1dce1a440698e77226e3e14337864d087a3e048898339067644c43638f870b5611ac0928693078e01f467f81b101bd07e637285a50a6e01820acc15903f21d64104c5390ae2113c772409b8ad244442f0809b0b7107e614c8159808a056457b416b836e01140e1816b1f0105660228f5702b236140f7c4e91dcd07761c28264834f15c41ab81dd084105660228ee71efa02042c2860120e23dea040c04501020564022808100a23d5c7c48ee700a237fc02882e703de3dec0d38cff2102022c4ae83a3056606c427841ef80a204cc73b850d01ba3e1a0acc05102b1069e260825b217102060408f671dc63d6c0d381ef0c2236020f7c571010a17ec2bb4081834e14440d38ef71bc602046b682ab090d020604280810955069e0228f571f123b9c0d386111b09069e7738f7d1bfe069c2ca8f68834f3b9c6ff8f7d03723e1425f81a706b23dea0d3cee702a20824359873482b33d5c7c483711b090206197808106ee0b642ac82ce82670b9c04a917481e710f403386692226133432b40ed89321afa038c33b0215017e25f825d1319011602f80ed008a01c407990f705ae001409985bb0022380409c81ed1c0d04ce0998b8f04b20fa2099c09504dd03ce0768071012a0fdc022800500be3dcc2188f551bfa3b9412c84871b0644d47bb8133027216ac7b58f710756426c0048f7519fa03cc1cc8f6f029f06c488a407181da017c0a7805f01da01c41a88f5480e303b4022800500e20bc40ac81331f160eac09c907b1f3505661788fa102b244c4775415985e20f82038c05f01da0114002807102663dac1d58f6d13ba3b92099c5a5080d01c602f8f7700e23db40768045000204cc8398f6a826716940a2404581da017c099815905ae011400880dd1bc5011604a8011065a09bc7068045226905661fb84311ef23d547728447226a03747bb413381da017c099814f9ee60bc47ce413380be03b40a782f102663d6c06e8eea829f017c7bc80ed026605547aa40af811605d40578236826704cc1788fa31f423d6c12d913507c104ce7b68f791eee1b3c3218ee481db04cc02f80ed029e06440ac81ef0686069c06384e905ad069e1d581ed1b16069c3398d8883df360c8aa84a90535069e2b5854282b3064402f81a700220b5c0ac8e0c834f3d547bc8d8304b6116a0acc25b02b10646076805f045505fe2d0860b019e04ba0aac56f05e9053e0aa8011029e38020b7c28304cd05662438d4c82ab017c26e8f6a829f017c26e40ed81da04ce02f90f681e715bc2dc8175223a02bc10c822301e606c40bf85dc824716e411f856b02ea1672076c0ed00be45a2076c12307560d0c076412382463d640cf80dd04b2017c7b58f9508ae07842398f8c8247017c247828b0af2017c145848f001a15ec67384e9195d01c67b684571eed017e02f8071024604cc06380951cfe053c7b04133824601c402f8132829f096410881e90ade08547dc41339ec2031c55a864d1f6e44dc70440d387de034a091c0711f3a017c7c890711de101c6038805f1b1a3d6207bc44b215d01c66c6807081bb15bc22740d3812a2ad432680d30b26) (q (ReplayFast.packedGroup 6 0x2c2278cea809f00041d48387009e0d9205fc5710002169416c83c5077e1c0c2a98272815f01c403e812d008a15bc28580bf0b5604cc0908095032a05c400582bd001e037470d8e19015e0e641d5814f1c2d04ce038807d025a01142b7850b017e28ea096c13300fa15bc038860902420fb405f804502b20d0c2d382bd008a04b41be4159808a04cc03e856f00e2182409083ed017e0af40ac816303a228ea0b1cd150b46346a0acc5a90b4e07441be4133806202fc005861e824306440998071017e0b9c1e88031024104ce05f8a890702187a06ec00f02aa196433f40bf817e01f42b780710a1603740b841218026003c33840bf80fa01c40908045017e031c09983cf001e004c10280fd1c5904ce038856f0c120fb42d380c7026604b410680fd02a904ce038856f0c120fb42d3818d025b0e5429140bf80e201f402281210ade18241f685a3017d048603e857b00e215bc09640ed82660fba072c0510ae501f60388051024203b4069807d0026003c0e98e23072a148c07240ed80fa011407682bd001e363470d40ed808a01f4038834301d904de02880d2824301c4090805102c601f41a18071018e048402281c90a890486038807d06860714076c27b018d01f603e80ed147e01f40768071018e09ec038807d01da0482096c44f018d03b603880ed09a607e409640ed838a01c404082bd00e215ec04081c50b460b9c0768565081e04b602d81d481db15ac196809500a20fdc076825b0d2a44d40f381f108ee0ebc2cb898c81db03b409b812d0d6d04de89a81e703e23782096c0a904b2117c0f08f4081db0a7c89a8ea281030e1409b82fd087211b203ec071025a020403e805101da28ec0388159018e44dc7224159856a05c2096c08100fa01c402880ed147604b4830825b213904b600784a31c9901f6038802d025a01c4028857b00fa08cc51c818f001e07346f2407d80a2056404a807c839b1cd47104159808a3e0c7c48f811f0e0386367825b0d6a1a6a040c08101c21ab47c940e180e200b4070812d8c161694269836707860a9a070c0710af6025402880e100fa1232070c0451f09020603880510102038409680ed147601c404080e100a203b404a815920be39143958eb882b301c4028808101c203b415a80c6825b04b404080e1002611742a88070825b0204070807102430144076c0451ef50386038860500a2169426986e5005a0384297862b012a0f0c1da8437019e04a203ec07d04b6128c0f381f11bb244d472b407d8b82096415a807d03d102060e28013010102fe227800f1be2128c2e04081838a01c404080bf0ad603b4811902909463f12076c605087a03b420882fd09ee136c29e85ec81db10f407685ec817f071404080710c0a0b9c330408180e200b40408121053e156402883f70432056405f84a9039a0d9c04a83a3025a3f0c04c84b6825b44d41ee8e9c817f1a7c4c680bf20660ad478a41218ab203ca040c071010204b40f1829f024104b630282e7087a15940ae8355025a104a040c071223a16e404081bd0266089a10cd03d1fa2128c81a41e3801e38ac2518e32838b01c405ec051024901c603880bd0ae213fc042418180ce3d820a8c0670b21029e88983830cad01c60388a3700e208640c090e1014e02f42b7852d000a04e4227800f1bd637c46f983ab20f636348ac40a7814e09ec0b940a7814e09ec2e840a7817a05440538259056a419c898855707bd05460a89160814f45842d2860307da0004019800f01560f5c6fb9113063200ea038c071014e058e2b98232814f08640388233014e151c28a800f0ac2384a053c2f1000a000405e85a5080e029c0a28fd0814f02f400285a5080e2fdc053411985e2442a038c07103c60492038c219024a0bc40028001017a1694203807102320c540b19019213a096478641638bc2058c8094119843201c409282f1038a40540c78118838b086403880bd0b4a049429b86b302330a543894071817a049403880bd062a0464178823b04b2079c84e81c4847700042d28005080e0bc40a28f1882330c5400285a5080e000408c4071800a1694203807105e2000400781451c6101c600285a5080e14dc038823b047e096414a8695213a175a11fcf471be219740058d4284770ad4007800b198101c600085f5006602ac88982fd0706132c0384219843206048b0821903022a2419242378cf6054a10cc219046e08cc3428219046e08cc5448606846f086411982bd0af6086411b823b017a0b8409c8171097a15844af900a84770864119857b00263f14544864e846f086411980bd0af628fc0b882370016344c5448684846f02f411d8a89046d08ee25e85612006428c68e42378dd6158c11b858d03da02b415b8e84846f08dc54a9004846f08a40f68fd0846701147ab422b897a000c20d83fe8433086406991191512074a072ce3901ca38fa112c28d1ef508662bd804503c702f40b5c27b02e1042e268810a82c7406c711811903e22a8480c41198b4a000c20d8163088a0ffc29e84a90719038e22b87c4817b038c05e916101dd038e14c80e281df019c7ce40e381c602f451980bd01c6078c29240e3830202f607180bd010902fe3418fd0817b046407183c104d215c42bb8097017e02f4361801b01dd05661ee903681e3019c7b940e381c6046417880f102b205ac7e182f10d76) (ReplayFast.packedGroup 6 0x1ea202bc15d014e10bc2358412803b025430582e70aa200540038439011214fc017838f05f20fcc02b819d01ae02543058015087202241c782f90aa205240b3801d018603142ac81b3019d035e10382c31c51015e0a5830108c2015a062c095018a04ba015c00300561ea40c480d682c307ac3078b730836060c00a81b1012a10740a940d780a235cc14a8d96805702640b08dcb0006035c015817b19720d3c0478dc882f705840048d5882c3035c6c6802a81af000c3c48bd30056182c1d580d70ce600446ab40d79b66464c06b402b805636640b0816900050586015843300062bf414a40b39aa219646ac40998aea000a015c051005602fc574402b817e00ac04c86c9047a05ec01580990d920b2422581e1001a32d204cc0bf012a0582015c0b309a600ac0c780010a5e0e8c04c418f8b4a134c30580cf059102ce05f85a50c1615bc2f583ed016500ae01583a3031d00ae05f8db309a60d0c297800100560034089418f817e36cc0bd86731b8d02ce305805109a6100c16486a5038202cc10d4089812a0d742318088831b090c1238148830308e4329417b8ad6142a0bcc78900d102fe25a80be82ef013413c417582d2054a06dc279035a036c3a04173815e081a07cc0f9044206620b8c05102db15c4075c82900d1024e10980928113182c044841481cf1e140a440c5899e0312045c36507b20d8a014c08b0052130412f840901d6039a0b5c0111c2d02ae57d80aa82cb36746d083231b3d058e18d86730da60eb46ac41598b4200dc0d083910b8a05dc2fe4075811600a403a908a81af358404a80b8815706640e580aa80c7018c6e040a786fe1a5c053402581ae05e432b802482af026c7e141518c16014488982fd002a19e41f5860d012a0e7c3288128829f0cf40bd914914220134011413f85ce0254840413b9b2a00446a741338012386a081c66720b503c6257828706a6040c17e40ab8092066433540339ace117c6e5402d8bea1694016803301f602ac1c180f1014d04b666480111a41029e05382fc824307f40bd914917f60cf4883859f050a188424a411b8e2e09e208cc6a11c69044e65d857b1a7902fe3058061017e100a087c4390029043629e849709b6104a085c14705ba1c5c00f4109875a0d2417682ea820f123c04240f5863a051a078c53d021503be2d2868081bb05240a381eb0312143a055c02d0155034e2d085c281470854051404f8a6e013a060c51d049502be0848002814302bc001407d80fa000a038c13d000501a6038800280cf0b840b6405b80b602f4077405b808a034c02d80671f2243dc03386c10b21016e100805580ce43da023ce7b00a239da001c003008a0154023854080ab011c08a800300aa011c0078d8d1ab10156023800f00aa3554247804f0ab2030202ac3a1008f003c00980471c1e000c8b18047001e002c0018cc51c260e1c17c8319060e0ecc70d40478006011c13d8068808f004c001805501ba011c14f813e808f016c247838705f2011c0508319102903761fb82e5001e004c2d280dd03aa123c2158407061a096489a8e3081bb1694269860b043e1b7c007800b1982076414a405580aa03740078013027e096c71940dd80aa003c02d848f009e156422782f51bf1016e0058567027d015617285a5080e000c06e801303aa003c17f82b90056016c1c5891b09a201541e640dd8b4a002c00180dd062a013c07840dd891e03c40d280dc81e303c46a3848b1a8903c6078813f08ae096467740f1827e27cc12c8cf281bb351c07a8d3e8183003c2278d4a817f134c272854b0c5d02ee25c81e6810f0eb45478087069902e68398087211102de1d98e4680ff1564228406980d210cc063819f03f605cc1518d7a8007000c06980030302000c03f80850d82082203fc00302a1008605b8d96800700842b9802100060432031c1b520b1009e21e90bc80070084001800f1c760dc4720402180c601fc042802700c602e404281a700261b047e690c3031200842d1853a8173018c00982991a22055c7e6406388e2018c001808505761b040058cbc80c7021400180630ae20bd41164063804e004c23881a7001e430c71986c101820762013c051020e44440ba85b9066a178c29380b9004e102c24783f48007000c0c08063000615ca05bd0c31fb9026e1a1808480c7000c031807f853204ea031c063010a000c04d807f034e004c7e68157218634440c4838b21dd01fe2d080bb070a0b1c17c406380060a6400980219f9a122c7e5400380060084069400382d60084087802101a60b942d28063004202dc30185650006066c08c81d709a6016c03f844909163c8a001c003016f018c01080b70b4a013c05f800103ae134c08981650a5d02fe178901903e60bc40be8f0c816f00840e940638042018c0f78f8280d7430c7924063804201ac2478063061d000e17280210bc21a743018259016e15bc03f800311261894211849f0d1a09248968152816f2dac03f40638bc20d0c17285f5000e077403f8063089101fe12c82b5090e4142035c021091e0d0c172800700d6002c1fd406b84b24274136406382ae0fea010c121010a14e405f824f017e14e407884670ae214b42d28001078a0e8c05f853901ba046c1d28333016e126c010807f00d606dc03140dd817e0372090c299010a048424783268243123c06ec5710026)))) (q (q (ReplayFast.packedGroup 6 0x2aac6f580d11d7a2bec75d818b0bbe3a9419b80cd1ac9025e0b280050036025c76a8ed1152a02147554097805a05940af8069012e35a40e18ed8812f1e247668ed908fe0544672404b805a0594002801b1d123a3c74582291d2900b600d802d00963b2402fc30900d1012e0b2801b00d2012c1848ec080970014034878900be04447708de101a23b7c57d809700960a8c6b580cd82a2046a04bc01b0109017e76181111d9d012e75381111d6500b67448e8b02223a5a002c005012e0fdc02880190daa375c28291371d5d00160508005003600b40258e891d223a5c54a80fd0909012e0028169015236a2016c02d000a006c02583091d123a441dd8e8a809715d4770402d803215d40668e94800b001401680970096017c09c806f019b3b7473791371bbd012e00d8005009610cc066801b15563a22025c04b00bf0014066404b812e00b400d83a7009601bc02f8e6b1cda399c1d581f5069239545b9405f955601ba025cdd31556373a016c019012d006e09d804b07ee006c0a2807d005a12945558404805b00b402583f700be3a4476d8477037213ba02fc145009600b409d801b02c201f43c485e707ee017c07d8e971d2a3a3406e86b50cce177c2298af881f700b407d8de1226e39c207dc145009600b409d801b02c20fdc02f86b501f6096c0bb40fb84ba426c34d86cf1bbd017e76b8e8f07b60f7c0dc8ed2809700b409d8161028a012c07d8ed51da23b5c762807f00be33840048df081f7012c016813b01f606440c782991d590646034878902760a64754418f80d204ec0c58eb300fe0e7466e418b85f614cc26240fb827601fc034816101f605ee16982cb03560c0207dc13b00fe051407d8ce517ee337a08dc2df023501fe034807f105103ee018813b00d2058407d811b8f5205a408d40fb85be01a2025c145005a04ec0b08e971d223a3c74a86cf1d1601a43c48e8d17ee3a1c17d851715bd00b609d8161017e01a42d2804f155a1ea42cf80010b4a03ec016804a828b05140b280510aea04920bbc3d7213610120b2c56f01d5051609d8161027a04ec0b283f700a202fc0b3814501423a1a0a2c2b50289059e0508eaa82cb04f4034416180020c540408698828b0f6c2518e70827704ec0b083e707ee01a42ba816102760f9c1fb80690ea60584750813b07ce0fdc0348e990b7a04ec0b083e7000205120b0c13b02bb0bc400883d6827704ec0ae8e850a223a620aec2f102b214e4008850682b33a2c0288e8682a32ab40b4811f0c7d04ee0948aab014104a687a84831d09049e009804482472ab4034410f82d201a203dc3e500f504367ac809b1ead03ce3428f5681a701a417380cd827201f2060c5a1156609942c380d2813b168413a82f88123156c4144077840e2ab2037c061007700644148aad05be15bc103818d022e0c6419d833900ee01bc805803b1d2101de3058095021e0d72037c019155a0b7c103818d022e0cec19c806f063207ac414856f0f12006405f86d31fda3f9c7f78b730122106c225812880c3014400c8fdf0c161e2441487a902d22ab47ec856f031205847f040578c160b84203801900ae0624276814b06021ac4355820705821ce202bc60b030606140d8824d22f605d200cc15d06d2006c00c8605087a014403080c70a520284112401b82ba006c302843d223e125c31e846b00c201f200dc43d08260bf402b841300321a4421e860505fa13dc88f810d05c2006c2d385650d7e162c06685ec803702740638051024a104c00c8691087a0bf427b84db0a320b5488f864d024e000c050807d00ee1adc2b7801b0986048c689409d887a181403040799fba1b3c7f040198032181421e805100c2028410840618f122bec414856f013a188a00cc55102ba025400c804b80061ea40b48afb02ed006621e911306720cec3638551012a193402880190902012c28f851b1449015e1aa80f28097154421e80610cde054200cc55122260cec19c80570c9a05740c5860900a21b1c337806f08d60f1c025827700f204ec00c801b0bee188c08580c104fe080a09dc4fb0c51014e1c786f900a5039e20d9113063207ac30a80e6825f420408ac2e70229047e1218241052d04562ae80ea8183191c24c80c100a211f206bc0af000605a455687a91052073c142856f09ce054a067cdb11b562a546d940bb8176029c00181690f5207fc01b818901b6031607c80c391b6054a05dc00302d22ab416f8037015e2e12059cd5b002236ca055c0030c061e240ac80ab02d22ab405782c50c6a024c11b40918cce0c1438285cd0af9009e0158027012202cc6e683ab03da0d242d78db48167009c04880b3009a029c05d84c1066102ee0158da701fa3682059c05b0a82016c015842900b6009c0488293014e004c00780b2804f02ec053804d00b6045401383a0817702ec02d80c305261502061c02b085102ee01580bb1b4e44dc6ae40bb967e1cd2048c02b1b32370c12e8091014e426c6aa40919b32013405d805a811735446ab81631aa90136061878915f6025400080510f5205a441482790312036c2ac856f0122013401b815d0116031406782951b2a047c0b240cf9ae235e40d18672818b00ac0288dc11b7e365c6b185f91ae5030e2a8813b0aa2030c55580111ae1030e0158d5d1a96097454c4089815e0222053c0031afa2aac6d1408981b6) (ReplayFast.packedGroup 6 0x42c0ef86388063014401980bd0062002c2ba814d203500c602b860b00620b9c00c80150aea01960b48007155a107437d806502a5015e02b8033061204da02bc03300a23e24414800b00a215bc03e8057029a417202bc56f061201f2023c00d201d00ce019807100a2006c187403380e201fc00c813d00a20fdc02984170d5e1c22005c0330016011c75d805300ad011e00580331d3e3aec014858e8067002c02880331d4a011c029816900520222023c00b00a200cc75283f7008e000c014807919ba088c75940338142002c033805300ae00cc0db818713e602a4225804a80cf002c02ccaab0865015e014811d01ad00ce6b28d6100520034656400b80ae0164414856f001a002c02880670636078436982eb0a9a006c019406780ae05a4154878900160254765405980b2015c5558e6080b3016400c805702d22ab416f841d040e405c0a982c300ce06fa02cc57500af0284005c051001618b403e8aab1cc5002e1fb80b900ae014402c8d630016337403f8664817301442ba8eb080b301447588059013102de7e98fcf07363f2a058c21d04420122045c2e902c602dc045409d846206bc01640018002060204bc0010225025600080b8810f00040434093800205fa041c0011569020600086e280ff000454440678002019a03cc0010dc901d600086c8802b000400a405f8002128202ec0012101014e000857a809f0004098404b80020b22021c001028100f600080ca8077000420a402d80021062003c001000d009e6dd8dc5004e35e2014c001091d006e000812e80272bec041400f80561b42002c107000300041fb801a8003006c002800f0002004c050814903d6051c0c481e5041e030a009c1690141000600d8005001e02843c4801b000220a42b780131c3e386c70b845f0052006401d8e1d09f23882014c001014220a42b78e1f08be1e2470b81e11c1d004e00980a1105215bc16f8169155a00040528011001200a400c803b202e1074103856702a60b0c0a881be805302843d48189000202941c48fcd02a2430c6ca40139e760282007c051001e3d5c00980258d6e3cea009c0511c22018463a400f80a20494028800110522ab42b781eb1556082c7944005803604f4050807d0ade00940028013082e014400781f71c7a006488c401380a2142c0b74005827a00141a18417027a000c050801b00a2003c00580291991001609e80030142006c0288013001e388c71a8019010203fc0024025803604f405080e4803714d4000401782f6046a002c019007a014405f81d100861adc35981a912e500060028095000201a400b81470312031200bc005012a043a000c0c70002005c002809500d23c8c5558fda8003006c14c8001002e141404b86d48003001406385a9000202c400d8005012a01fc00b801b1e4a41c482240018b5200140588001002e006c002809500d21d4c556816900fe009408f809d01e900966b990711b6d000600b801b000a0254034878900b200943a98829155a05a43d482df00fe15642ad856f0312065c01680f5040e024c11081530562000417e836906463c848389040800307ac04a80010c82035402983470a02032435b834b00ba29f453c8a2903ce252403c82350c62085a016c2c3043a06fc16840258b5202c40024017800a025400d801700fe0c540584017802e001404a8069004a00b402585751ea5012e0258005012a017a025c005002e02540168433003612ec8378484805b009400b8005012a01a404b802d0aea4032016c097004a001404a8069105215bc80580fd1fdd0096002809500d200945558017004a00b47f882cd092500b63248005012a005c04b8ffd01fa3fda012c005002e025403480251dfe0c2479b402597ee006a00bc01b000a02540348789004a20a40b487a9002e15640c480b1009e00b46d48295049a10cc0af8f431e5e3ce46f883ab01a20d340e38f44805b001400d8017012a01a405888290ab2013c3d48189004a012c17f802d08663d1c0fd80ad218606c403a8d7e804b0094025801b019a2fdc8388f08819b001400d8095002e3fec0af84b2813b06f403a40258036001404a8001004a03347f240258096006c002809500d21e2406e8fef1fce1ea40c48feb002e3fa41918e550959005e04a80691052156c2ac87a902d22ab43c480f9013a054c1c9812b0502005c064802481bb006c00280950002033618a80ef0163025403481690f520b7c08591230162054a025c005012a059200dc01b000a02540258069019a1d4c7e140cd8036001404a804b00d20bc43a98fd68037012c00d8005012a01a43d48189105215bc2ad855902d23f1c7e881850306093414f81b10b8e038a025c04b05e2001404a8097002237b2025c04b000a025403480c715563c32063c005012a05b204bc02d0009012e002809500d200b47878829155a15642ad856f03d63c640f3895f049a1ee414f402d812a2aac0344005805a012c55580051cc205740168aab00970014137402d800a04a200dc2f10905001600d802d07ee0064002804b1d121214252815901420c5c0378e96809700b400c83f70036012c063805703ee129a02bc0a1008d012e016801907ee2aac20283d7213602a42de8056800b00b402883f7000a3a3c1ed8aab02cd00b6002801b02ca00b4365804b02ca001400d80971d723afc03487891d6e)) (q (ReplayFast.packedGroup 6 0x240088021008e34b2004c0210022046400480310083000c414815f0ade16c423f90568063000c0088d2f20e233b2004c003002200840048031004201041ce90468083000c33a90a28063004401881211fb100c60088d1300423f5423f8fdc8023000c0088fd715563c7a016c279003300fc3d44011805a00440188599003100c62cc8fda80230044020807f0062354a020c0111c2200441848a991c4609341b79093095220a42ac855b0aba017435880628023010463a8aab00223c32020c07f20e23c940e18d728063070c71d402d8006008403487a9031206147ea825908650086001806900a61ea40c48021052a01ac6b94027800605e200ec00300d2009c00e8053005a3f5408a8fdd000e02047f0847f1df63f6c25e80011d023a1a016c053005a006c17b402d804e0074015c02b1e121584805402b822a001c00d86491e0a33a423f8f030002158c72f4027803a014c012878920023c047f385611fb100960018068803b014c001801b1ff63f5c7f28d1700d205a43c48ff71fe60eac77f895d1ffa00347e3814903d600741b4837505f20bf47fa841b01822dcc7fc401d80063f945c98ff6802b37540398e308017000c07540099a5a34bc0888d3a8007000c02f800300a20024033800b008200aa004c0030f1201f2001c015001201440018fdb0016019c03e801995563c8a001c01500a200240018019003a3f7482690550016019c013807d20ae416435486670062040200ec0510012000c00e8fd90016019c03e8aab1e41007602885df004a002c033807d155600b405f801d00fe10cc23f8cec805b0064028800b00ce01f40168189028e052c0ad81eb0afe0404081905c805b014435b8184804b177c00c80511fbe00940308fe30d6a0e6c5bc85b2804b01447ab80250c0d000e0048051000600ae7e180510b01000e004801500a20b9c001805d0056011480a402b80120144173800300ba00b401580271a6a0e7482c402d80a2404c0068d3080570144173805d025a177c028819308fe0e742db8379203a01e480740038012000c013802b036e0acc015801500a200b47914045801a34ca016c1b70386037c219805107f6013a013c00b00120054028905100ce415c047904500ea3c9431d8d3480070024028802720b2096c79d8002804f0024013825b002a0144080837103d636f42518185152e016a013c01500a2414c6e090c30386064c82380291a7500260228003012201140168009003a002c032401d817e000c033801c80130024022802d0056000c013804d010e27cc225804b1f89013604389f31556112c0258432805b01140018575008a000c0048027002a00b400c8071009900b60228009004e022c03783ab21122e4c2548369005a03dc17c408b802a01c46ca80a7016636bc0708db480e306dc1d9854880df0114001806f008a000c004802908662aac6cc86111fe10116022807f014201be00c80150f52167c556406580de0282022c009004e0054173805d008a01947e58fc91a223f4c0c980791f8a31cc1914065804e002417380a100ba3cec12c806500f20a7a032c06500db3c44675847f0865019600a8f12808b028401384471e7500260328133008a2aac03280091be50196032804500da34745558cf280db01fc0368da122c600a47f5406d80fe2aac0148d7b22c610ca022c065008a00940aa4065804e3f34050803b95563c52018c0e70c31009e01d8031002a0144173806500ba00a401380a102120162032c03102d500ee018800d1a3202845558cf0806300c401d800d00ca347436c81ed1962014c68a4065801a00ec01880a105d2004466886d901d207b402980588063006c0148011006100ee093801500763ffc5558f388077003400a82e70076346c801805d09aa367a01dc00b05d20054008836b027e00a4018c08b0ce5009603f8002802b019400a8051004a01f40338030804b014401d802500cb005403280a1007605a401b859b06b5019e076809880cb02840b48015014200dc1c44015802a04f4028807100fa028403f80ed0016181a00ac06501420d3c00c80670029019608e8065001604341a7801480cb006403380bc807700ec06940578002001a01dc60b05ce015c0338169006e2ab416f81390126081c03284c9099e090c188803a80cf05a401b82e7000e2ab416f8173000305a4000405785ce001c0b48037027202ac0008056806300c40794001828e0b740a480f902a60124036800080bf1e24050400b8062028402f8031014215d401880a10f1200c400580670113053405040678062028401980150f52062414a8f18806700346a08d470f520c6c0c490c30da6025a018c0510062019c1a1803305ce001c55583fa80cf00c4019806700a20224690801580320b9c0b48829055215bc0328014811300cc02fc16905520b9c00387a9007e007c0c6805e80cf019c01880510066002c67691311a7215bc09a4067806600c4005805105ce01740b48789000e00dc1548253013a019c8228db720820fec82181b70bbe096408288f104c6242a033c03300a205a401b82e700ba019c0158dbd1ae61b6c6e0406780661e240288169006e019c5558f2480cf01440db84e91e421b347914033806200cc028800319fe01fc57b4031801a00c2024c1bb037a012202bc60b02d21e243d48afb01b6017c13c8079022e) (q (ReplayFast.packedGroup 5 0x3c8618502801f000c6cd8d9f1b3a36846d28d4f1ade2334658400d800601a45568239000601a43d4816901b6000c034808302d200b2005c20f20ee001e0018122800b0154005800d000a006c0bd80050036014c042800d02d21e2400b82df0f52042c02481ab0e2e03640a9808d068202d403d40058aea003c00280af05be01da002c115000e05a400280110032008a008c115000e00640b4801f0f120b7c0c680110dad003e08a800702d21e2457d80130ea61ea42b7800f01ea00fc011801184f2000c110815300860d04157853f08f200f2007c7530002004c2b7878900060edc1778032801b05a4414803705be2ab43d4856f03120034057820701560e2401a835a801b1ea40c48169006e05c4414856f003a0a541ea400b80aa008402a8011001a002c715800f1baa026c00085631c59003e00180a5001e000400a822f02be38ca007c003001e38c40af86f51c65003e01c81b1015a38b2005c0550022003c00680270052002c0b484f48017002c015800d06861e2400d8a9904b23c540368f12805700341a180ce8017003400582a31e3100a600681570f1205a47e484f500563f441518d94801f01542ba8055002200340078645004f026c000400f80aa00440068343004e0214000800d0686045400b805d151e003a013c0271fa640f40518ea2804f01540088257001b003401d800d00b2014c3d48189052a430c6b8400d801a009c7e48fcb1f9a00a42b780128053177c3a98001066e00746ca400d801a009c7e28fcb1f9e00bc7428fc9006215c47e680290bbe34440c990c3016e13fc6ca403180063f1c000826107f100be0018fc91f8e00a468880df036200e47e885d5000219f41078174801b009c0178059001a2aac789400d800600a401880df0c7606c47878039001900c66938ceb226e331a017c003004e15d4017901f2042409c812836d1d3500be0148016802301540088753004220a43d4856f031200bc14a8f15218602ec0298432805f000400e8fcd1fa20d8405d402180060c7a008c0550ea615d4008834300022aac78c8169022a001c04480371cc2015c01740118b320e22006cde71e223c640688f16801712f486440098ade002a000c00300d200440008cc900220004689800d1a6e00241848d3a8013000c0088001001234bc0108d2d045633b2006c0110002344c0fa817d19d900060068001002200847e1882905c2001c2b7801d005d000679d8259001220a42b78aad03d6004408a800700423ca4017820b0002398a004c003001241240109043006240548388f228063002400880448013002463b8009002204b40188009001a3cec02086ba8063) (ReplayFast.packedGroup 2 0x4a04f4002800300d21ea40018069000e050c0c480c30012000c034800b0ea60002005c00d05fe002c00e400d800601a43a9800300d200040058829029e05a416f8aad0f5215bc11c8189001a088405880f9063a076c07881ad013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35858 : (runProg 6 (evenMask 217) (s35858,get4 s35858 0) p35858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h53 h57 h68 h74 h77 h83 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u67 := (R u83 (R u68 (R u65 Z117 65) 68) 83)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s35858 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4780,(R (R Z7719 u89 89) u119 119),(R u65 Z28 65)⟩,⟨Z1351,(R Z5584 u126 126),Z1351,Z1351⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6380,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2921 113),(R Z7207 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,Z5072,Z356,Z356⟩,⟨(R u96 Z1547 96),(R Z5748 u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,⟨Z3080,Z7317,Z3080,Z3080⟩⟩,⟨⟨(R Z721 u77 77),Z5259,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1770,(R Z5895 u77 77),Z1770,Z1770⟩,⟨Z2401,Z6951,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7438 u77 77) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5456,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1954,(R (R Z6220 u74 74) u119 119),Z1954,Z1954⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7084 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3707,Z7534,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R Z4857 u126 126),Z7742,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u83 Z1403 83),Z5651,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2142,(R (R Z6517 u89 89) u119 119),Z2142,Z2142⟩,⟨Z2988,(R (R Z7247 u74 74) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z478,Z5127,Z478,Z478⟩,⟨(R u96 Z1599 96),Z5785,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z6700 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3145,Z7360,Z3145,Z3145⟩⟩,⟨⟨Z767,Z5288,Z767,Z767⟩,⟨Z1832,Z6046,Z1832,Z1832⟩,⟨(R u112 Z2435 112),Z6992,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,(R Z7455 u77 77),Z3436,Z3436⟩⟩,⟨⟨Z1140,Z5493,Z1140,Z1140⟩,⟨Z1976,(R Z6280 u119 119),Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R (R Z7124 u89 89) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3830,Z7550,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z277,Z4904,Z7770,Z277⟩,⟨(R u96 Z1450 96),Z5697,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z6560,Z2179,Z2179⟩,⟨Z3028,(R Z7264 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z557,(R Z5163 u126 126),Z557,Z557⟩,⟨(R u96 Z1643 96),(R Z5816 u126 126),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2315,(R (R Z6902 u74 74) u77 77),Z2315,Z2315⟩,⟨Z3176,Z7376,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5332,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1865,Z6108,Z1865,Z1865⟩,⟨(R u112 Z2475 112),Z7025,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R Z7478 u77 77),Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1209 32),Z5533,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6318 u77 77),Z2016,Z2016⟩,⟨Z2776,Z7144,Z2776,Z2776⟩,⟨Z3879,Z7566,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z320,Z5053,Z7811,Z320⟩,⟨Z1489,(R Z5723 u126 126),Z1489,Z1489⟩,⟨Z2217,Z6608,Z2217,Z2217⟩,⟨Z3050,(R Z7297 u77 77),Z3050,Z3050⟩⟩,⟨⟨Z628,Z5211,Z628,Z628⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5855 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2349 48),Z6927,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,Z7397,Z3234,Z3234⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),(R Z5410 u126 126),(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1919,Z6168,Z1919,Z1919⟩,⟨(R u113 Z2516 113),Z7058,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R (R Z7518 u89 89) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z1255,Z5562,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z6346 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2843,(R Z7187 u74 74),Z2843,Z2843⟩,⟨Z4733,(R Z7703 u89 89),Z4733,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4802,(R (R Z7727 u89 89) u119 119),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5603,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2116,Z6389,Z2116,Z2116⟩,⟨(R u113 Z2933 113),(R (R Z7211 u74 74) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z379 u4 4),Z5091,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1559 96),(R Z5752 u126 126),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6670,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3099,(R Z7345 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z737,Z5263,Z737,Z737⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5934,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2405 48),(R Z6955 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R (R Z7442 u77 77) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1095,Z5463,Z1095,Z1095⟩,⟨Z1959,(R Z6232 u74 74),Z1959,Z1959⟩,⟨Z2661,Z7089,Z2661,Z2661⟩,⟨Z3738,Z7538,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4875,Z7747,(R u65 Z221 65)⟩,⟨(R u32 Z1414 32),Z5658,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,(R Z6528 u89 89),Z2153,Z2153⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z7251 u74 74),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z519,Z5138,Z519,Z519⟩,⟨(R u96 Z1603 96),Z5792,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,Z6712,Z2295,Z2295⟩,⟨(R Z3152 u126 126),Z7364,(R Z3152 u126 126),(R Z3152 u126 126)⟩⟩,⟨⟨Z775,Z5297,Z775,Z775⟩,⟨Z1845,Z6068,Z1845,Z1845⟩,⟨(R u48 Z2457 48),Z6999,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3452,(R Z7459 u77 77),Z3452,Z3452⟩⟩,⟨⟨(R Z1144 u85 85),(R Z5501 u126 126),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1988,Z6292,Z1988,Z1988⟩,⟨Z2734,Z7128,Z2734,Z2734⟩,⟨Z3859,Z7554,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z287,Z4926,Z7777,Z287⟩,⟨(R u96 Z1457 96),Z5704,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2188 u74 74),Z6572,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3032,(R Z7269 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z563 u67 67),Z5173,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1647 96),(R Z5830 u126 126),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2327,(R Z6908 u74 74),Z2327,Z2327⟩,⟨Z3182,Z7382,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5368,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6116,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2479 112),(R Z7037 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,(R (R Z7483 u77 77) u119 119),Z3536,Z3536⟩⟩,⟨⟨(R u32 Z1218 32),Z5539,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R Z6325 u77 77),Z2025,Z2025⟩,⟨(R (R Z2785 u114 114) u126 126),(R Z7163 u119 119),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,⟨Z3885,(R Z7691 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z335,Z5060,(R Z7827 u119 119),Z335⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5730 u126 126),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2226,Z6620,Z2226,Z2226⟩,⟨Z3055,(R Z7302 u77 77),Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5221,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u48 Z2359 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3250,(R Z7403 u77 77),Z3250,Z3250⟩⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),Z5420,(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1924,(R Z6178 u74 74),Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z7066,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7522,Z3619,Z3619⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5569,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2065 112),Z6362,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2852,(R (R Z7193 u74 74) u77 77),Z2852,Z2852⟩,⟨Z4751,(R Z7707 u89 89),Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4812,Z7734,(R u2 (R u1 Z44 1) 2)⟩,⟨Z1364,Z5624,Z1364,Z1364⟩,⟨Z2130,Z6398,Z2130,Z2130⟩,⟨Z2958,(R (R Z7239 u74 74) u89 89),Z2958,Z2958⟩⟩,⟨⟨(R u68 Z392 68),Z5101,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1575 32),Z5764,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z6682,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,(R (R Z7349 u89 89) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z741,Z5267,Z741,Z741⟩,⟨(R Z1813 u67 67),Z5946,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2411 48),(R Z6982 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3392,(R Z7447 u77 77),Z3392,Z3392⟩⟩,⟨⟨(R u21 Z1104 21),Z5476,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1966,Z6256,Z1966,Z1966⟩,⟨Z2672,Z7093,Z2672,Z2672⟩,⟨Z3760,(R Z7542 u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z247,(R Z4896 u126 126),Z7758,Z247⟩,⟨(R u32 Z1426 32),Z5662,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z6535,Z2159,Z2159⟩,⟨Z3006,(R Z7255 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z541,Z5144,Z541,Z541⟩,⟨(R u96 Z1607 96),Z5807,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2307,(R Z6890 u89 89),Z2307,Z2307⟩,⟨(R Z3156 u126 126),Z7368,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5305 u126 126),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,Z6084,Z1852,Z1852⟩,⟨(R u48 Z2465 48),Z7003,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3458,(R (R Z7470 u77 77) u119 119),Z3458,Z3458⟩⟩,⟨⟨Z1148,(R Z5506 u126 126),Z1148,Z1148⟩,⟨Z1993,(R (R Z6308 u77 77) u89 89),Z1993,Z1993⟩,⟨Z2754,(R Z7133 u119 119),Z2754,Z2754⟩,⟨Z3863,Z7558,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4965,(R Z7787 u119 119),(R Z294 u66 66)⟩,⟨(R u21 Z1477 21),Z5712,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2193,Z6584,Z2193,Z2193⟩,⟨Z3042,(R (R Z7274 u74 74) u119 119),Z3042,Z3042⟩⟩,⟨⟨Z588,Z5184,Z588,Z588⟩,⟨(R u96 Z1651 96),Z5834,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2335,(R (R Z6913 u74 74) u119 119),Z2335,Z2335⟩,⟨Z3223,(R Z7388 u119 119),Z3223,Z3223⟩⟩,⟨⟨(R u83 Z971 83),Z5376,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1900,Z6136,Z1900,Z1900⟩,⟨(R u112 Z2483 112),(R Z7043 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,(R Z7487 u77 77),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z1232 96),Z5547,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),(R Z6332 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2797,(R Z7174 u74 74),Z2797,Z2797⟩,⟨Z4512,(R Z7695 u89 89),Z4512,Z4512⟩⟩⟩,⟨⟨⟨Z342,Z5064,Z342,Z342⟩,⟨(R u32 Z1522 32),Z5738,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2230,Z6636,Z2230,Z2230⟩,⟨Z3066,(R Z7306 u77 77),Z3066,Z3066⟩⟩,⟨⟨Z678,Z5231,Z678,Z678⟩,⟨(R u2 Z1730 2),Z5865,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2363 48),(R Z6940 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3262 u119 119),(R (R Z7407 u77 77) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z5430,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z1931,(R Z6196 u74 74),Z1931,Z1931⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z7072 u77 77),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3654,Z7526,Z3654,Z3654⟩⟩,⟨⟨Z1315,Z5576,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z6368,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R (R Z7197 u74 74) u77 77),Z2865,Z2865⟩,⟨Z4760,(R Z7711 u89 89),Z4760,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4843,Z7738,(R u68 Z185 68)⟩,⟨Z1383,Z5643,Z1383,Z1383⟩,⟨Z2135,(R Z6504 u89 89),Z2135,Z2135⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7243 u74 74) u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u2 Z470 2),Z5114,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1579 32),Z5776,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),(R Z6689 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,Z7353,Z3121,Z3121⟩⟩,⟨⟨Z746,Z5281,Z746,Z746⟩,⟨Z1818,(R Z6036 u74 74),Z1818,Z1818⟩,⟨(R u112 Z2431 112),(R Z6986 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,(R Z7451 u77 77),Z3397,Z3397⟩⟩,⟨⟨Z1134,Z5480,Z1134,Z1134⟩,⟨Z1970,Z6272,Z1970,Z1970⟩,⟨(R Z2676 u114 114),(R Z7120 u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3764,Z7546,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z262,Z4900,(R Z7763 u119 119),Z262⟩,⟨(R u96 Z1440 96),Z5681,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,Z6548,Z2167,Z2167⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7260 u74 74),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z548,Z5152,Z548,Z548⟩,⟨(R u32 Z1633 32),(R Z5812 u126 126),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2311,(R Z6897 u119 119),Z2311,Z2311⟩,⟨Z3165,Z7372,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5309,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1857 68),Z6098,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2471 48),Z7007,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7474 u77 77),Z3467,Z3467⟩⟩,⟨⟨(R Z1173 u19 19),Z5520,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2004,(R Z6312 u77 77),Z2004,Z2004⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7138,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3875,(R Z7562 u119 119),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z300,Z5011,(R Z7793 u119 119),Z300⟩,⟨(R u21 Z1483 21),Z5716,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2204,Z6596,Z2204,Z2204⟩,⟨Z3046,(R (R Z7288 u74 74) u119 119),Z3046,Z3046⟩⟩,⟨⟨(R u68 Z600 68),Z5191,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1655 96),Z5847,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2344 u77 77),(R Z6917 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3228,(R Z7393 u119 119),Z3228,Z3228⟩⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z5393,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1907,Z6152,Z1907,Z1907⟩,⟨(R u113 Z2511 113),(R (R Z7049 u74 74) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,(R Z7514 u89 89),Z3589,Z3589⟩⟩,⟨⟨(R u96 Z1241 96),Z5555,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R Z6338 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7183 u74 74),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨(R Z4716 u126 126),(R Z7699 u89 89),(R Z4716 u126 126),(R Z4716 u126 126)⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5068,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1533 32),Z5744,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2236,(R Z6640 u119 119),Z2236,Z2236⟩,⟨Z3074,Z7312,Z3074,Z3074⟩⟩,⟨⟨Z694,Z5247,Z694,Z694⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5869 u126 126),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2378 112),(R Z6945 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7434 u77 77) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u68 Z1029 68),Z5439,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1943,(R Z6208 u74 74),Z1943,Z1943⟩,⟨Z2647,(R Z7076 u77 77),Z2647,Z2647⟩,⟨Z3672,Z7530,Z3672,Z3672⟩⟩,⟨⟨Z1327,Z5580,Z1327,Z1327⟩,⟨Z2084,Z6374,Z2084,Z2084⟩,⟨(R Z2888 u119 119),(R (R Z7201 u74 74) u77 77),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨(R Z4766 u126 126),(R Z7715 u89 89),(R Z4766 u126 126),(R Z4766 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z4782 u126 126),(R (R Z7723 u89 89) u119 119),(R u65 Z30 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5585,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2110,Z6384,Z2110,Z2110⟩,⟨(R u113 Z2924 113),(R Z7208 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z357,Z5077,Z357,Z357⟩,⟨(R u96 Z1548 96),Z5749,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2241,(R Z6660 u119 119),Z2241,Z2241⟩,⟨Z3081,Z7319,Z3081,Z3081⟩⟩,⟨⟨(R Z723 u74 74),Z5260,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5914,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2402 48),Z6952,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R (R Z7439 u77 77) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5459,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1955,(R Z6224 u74 74),Z1955,Z1955⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7085,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3708,(R Z7535 u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4858,Z7743,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u83 Z1404 83),(R Z5652 u126 126),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2144,(R (R Z6519 u89 89) u119 119),Z2144,Z2144⟩,⟨(R (R Z2993 u114 114) u126 126),(R Z7248 u74 74),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨(R u2 Z479 2),Z5132,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1600 96),Z5787,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z6704,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3146,Z7361,Z3146,Z3146⟩⟩,⟨⟨(R Z772 u77 77),(R Z5290 u126 126),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1840 u4 4),Z6048,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2436 112),Z6996,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R Z7456 u77 77),Z3437,Z3437⟩⟩,⟨⟨Z1141,Z5496,Z1141,Z1141⟩,⟨Z1977,Z6282,Z1977,Z1977⟩,⟨(R u113 Z2713 113),(R Z7125 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3831,Z7551,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z281,Z4910,Z7771,Z281⟩,⟨(R u96 Z1451 96),(R Z5700 u126 126),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6564,Z2183,Z2183⟩,⟨Z3029,(R Z7265 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R Z559 u67 67),Z5164,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1644 96),Z5824,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2318,(R Z6903 u74 74),Z2318,Z2318⟩,⟨Z3179,Z7377,Z3179,Z3179⟩⟩,⟨⟨Z920,Z5336,Z920,Z920⟩,⟨Z1871,(R Z6110 u77 77),Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z7028,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,(R (R Z7479 u77 77) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1210 32),Z5534,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R Z6320 u77 77),Z2018,Z2018⟩,⟨(R (R Z2781 u114 114) u126 126),Z7151,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,⟨Z3880,(R Z7688 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z5056 u126 126),(R Z7813 u119 119),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5724,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2219,Z6612,Z2219,Z2219⟩,⟨Z3051,(R Z7298 u77 77),Z3051,Z3051⟩⟩,⟨⟨Z634,Z5213,Z634,Z634⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2350 48),(R Z6928 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3235,(R (R Z7400 u77 77) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z1015 u4 4),Z5411,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1920,(R Z6172 u74 74),Z1920,Z1920⟩,⟨(R u113 Z2518 113),Z7059,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,(R Z7519 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5563,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u112 Z2058 112),(R Z6348 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2844,(R (R Z7188 u74 74) u77 77),Z2844,Z2844⟩,⟨Z4736,(R Z7704 u89 89),Z4736,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4804,(R (R Z7728 u89 89) u119 119),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5605,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2122,Z6391,Z2122,Z2122⟩,⟨(R u113 Z2936 113),(R Z7213 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u68 Z380 68),Z5093,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R Z1570 u126 126),Z5757,(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R u48 Z2254 48),Z6672,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,(R Z7346 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z738,Z5264,Z738,Z738⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z5938 u119 119),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2407 48),Z6956,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,(R (R Z7443 u77 77) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1099 21),Z5472,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1960,(R Z6234 u77 77),Z1960,Z1960⟩,⟨Z2662,Z7090,Z2662,Z2662⟩,⟨Z3741,Z7539,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4878,(R Z7750 u119 119),(R u65 Z227 65)⟩,⟨(R u32 Z1419 32),Z5659,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2154,(R Z6530 u89 89),Z2154,Z2154⟩,⟨(R (R Z2998 u114 114) u126 126),(R Z7252 u74 74),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z522,Z5139,Z522,Z522⟩,⟨(R u96 Z1604 96),(R Z5794 u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2300,(R Z6884 u74 74),Z2300,Z2300⟩,⟨(R Z3153 u126 126),Z7365,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z777,Z5298,Z777,Z777⟩,⟨Z1846,Z6072,Z1846,Z1846⟩,⟨(R u48 Z2460 48),Z7000,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3454,(R Z7460 u77 77),Z3454,Z3454⟩⟩,⟨⟨(R Z1145 u85 85),Z5502,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1989,(R Z6294 u77 77),Z1989,Z1989⟩,⟨Z2748,Z7129,Z2748,Z2748⟩,⟨Z3860,Z7555,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z288,Z4932,Z7781,Z288⟩,⟨(R u96 Z1458 96),(R Z5705 u126 126),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z6576,Z2189,Z2189⟩,⟨Z3035,(R Z7270 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z564 u67 67),Z5177,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1648 96),Z5831,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2329,(R Z6909 u74 74),Z2329,Z2329⟩,⟨Z3184,(R Z7384 u119 119),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z5371 u126 126),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6130,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3540,(R (R Z7484 u77 77) u119 119),Z3540,Z3540⟩⟩,⟨⟨(R u32 Z1219 32),(R Z5540 u126 126),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),(R Z6326 u77 77),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2786 u114 114) u126 126),(R Z7168 u119 119),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,⟨Z3886,(R Z7692 u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z336,Z5061,Z7848,Z336⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5731,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2227,Z6624,Z2227,Z2227⟩,⟨Z3056,(R (R Z7303 u77 77) u119 119),Z3056,Z3056⟩⟩,⟨⟨Z671,Z5224,Z671,Z671⟩,⟨Z1723,(R Z5860 u126 126),Z1723,Z1723⟩,⟨(R u48 Z2360 48),(R Z6936 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3253,(R Z7404 u77 77),Z3253,Z3253⟩⟩,⟨⟨(R u83 Z1019 83),Z5423,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1927,(R Z6180 u74 74),Z1927,Z1927⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7067,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3620,Z7523,Z3620,Z3620⟩⟩,⟨⟨Z1307,(R Z5570 u126 126),Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6363,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2853,(R (R Z7194 u74 74) u77 77),Z2853,Z2853⟩,⟨Z4753,(R (R Z7708 u89 89) u119 119),Z4753,Z4753⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4818,Z7735,(R u2 (R u1 Z45 1) 2)⟩,⟨Z1373,Z5628,Z1373,Z1373⟩,⟨Z2131,Z6400,Z2131,Z2131⟩,⟨Z2959,(R (R Z7240 u74 74) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z403,Z5107,Z403,Z403⟩,⟨(R u32 Z1576 32),Z5765,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z6684,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,(R Z7350 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z742,Z5272,Z742,Z742⟩,⟨(R Z1814 u67 67),Z5950,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2428 112),(R Z6983 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,(R Z7448 u77 77),Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1105 21),Z5477,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1967,Z6260,Z1967,Z1967⟩,⟨Z2673,Z7094,Z2673,Z2673⟩,⟨Z3761,Z7543,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4897,(R Z7759 u119 119),(R u2 Z258 2)⟩,⟨(R u32 Z1430 32),Z5671,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z6536,Z2162,Z2162⟩,⟨Z3009,(R Z7256 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z542,Z5145,Z542,Z542⟩,⟨(R u96 Z1608 96),(R Z5809 u126 126),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,Z6891,Z2308,Z2308⟩,⟨Z3157,Z7369,Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5306,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1853 68),(R Z6088 u119 119),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2466 48),Z7004,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,(R Z7471 u77 77),Z3460,Z3460⟩⟩,⟨⟨(R u21 Z1152 21),Z5507,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1996,(R Z6309 u77 77),Z1996,Z1996⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7135,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3864,Z7559,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4971,Z7790,(R Z295 u66 66)⟩,⟨Z1478,Z5713,Z1478,Z1478⟩,⟨Z2201,(R Z6586 u119 119),Z2201,Z2201⟩,⟨Z3043,(R Z7277 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R Z590 u4 4),(R Z5185 u126 126),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1652 96),Z5836,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,(R Z6914 u74 74),Z2338,Z2338⟩,⟨Z3224,Z7389,Z3224,Z3224⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5381,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1901,Z6140,Z1901,Z1901⟩,⟨(R u112 Z2484 112),(R Z7044 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3572,(R Z7488 u77 77),Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1235 96),Z5548,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),(R (R Z6333 u77 77) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2807,(R (R Z7177 u74 74) u89 89),Z2807,Z2807⟩,⟨Z4536,(R Z7696 u89 89),Z4536,Z4536⟩⟩⟩,⟨⟨⟨Z346,Z5065,Z346,Z346⟩,⟨(R u32 Z1523 32),(R Z5741 u126 126),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2231,(R Z6637 u119 119),Z2231,Z2231⟩,⟨Z3067,(R Z7309 u89 89),Z3067,Z3067⟩⟩,⟨⟨Z679,(R Z5233 u126 126),Z679,Z679⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z5866 u126 126),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2364 48),(R (R Z6942 u77 77) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R Z7408 u77 77),Z3264,Z3264⟩⟩,⟨⟨(R u83 Z1024 83),Z5432,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1932,(R Z6200 u74 74),Z1932,Z1932⟩,⟨Z2628,(R Z7073 u77 77),Z2628,Z2628⟩,⟨Z3656,(R Z7527 u119 119),Z3656,Z3656⟩⟩,⟨⟨Z1316,Z5577,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z6370,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,(R (R (R Z7198 u74 74) u77 77) u119 119),Z2866,Z2866⟩,⟨Z4762,(R Z7712 u89 89),Z4762,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4848,Z7739,(R u68 Z186 68)⟩,⟨(R Z1385 u19 19),(R Z5645 u126 126),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2136,(R Z6508 u89 89),Z2136,Z2136⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z7244 u74 74) u89 89) u119 119),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z471,Z5116,Z471,Z471⟩,⟨(R u32 Z1580 32),(R Z5781 u126 126),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),(R Z6692 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7354,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z747,(R Z5283 u126 126),Z747,Z747⟩,⟨Z1821,Z6040,Z1821,Z1821⟩,⟨(R u112 Z2432 112),(R Z6987 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,(R Z7452 u77 77),Z3399,Z3399⟩⟩,⟨⟨Z1137,Z5484,Z1137,Z1137⟩,⟨Z1971,Z6274,Z1971,Z1971⟩,⟨(R Z2677 u114 114),(R Z7121 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3827,Z7547,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z263,(R Z4901 u126 126),(R Z7764 u119 119),Z263⟩,⟨(R u96 Z1444 96),Z5686,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,Z6552,Z2168,Z2168⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7261 u74 74) u119 119),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z550,Z5156,Z550,Z550⟩,⟨(R u32 Z1636 32),Z5813,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2312,Z6899,Z2312,Z2312⟩,⟨Z3166,(R Z7373 u119 119),Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5310 u126 126),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1859 68),Z6100,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2472 112),Z7008,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R (R Z7475 u77 77) u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u83 Z1180 83),Z5521,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2007,(R Z6313 u77 77),Z2007,Z2007⟩,⟨Z2763,Z7139,Z2763,Z2763⟩,⟨Z3876,(R Z7563 u119 119),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z308,Z5028,Z7795,Z308⟩,⟨(R u21 Z1484 21),Z5720,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2205,Z6600,Z2205,Z2205⟩,⟨Z3047,(R (R Z7289 u74 74) u119 119),Z3047,Z3047⟩⟩,⟨⟨(R Z614 u74 74),(R Z5192 u126 126),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1656 96),(R Z5848 u126 126),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2345 u77 77),Z6918,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3229,(R Z7394 u119 119),Z3229,Z3229⟩⟩,⟨⟨Z989,Z5394,Z989,Z989⟩,⟨Z1911,(R Z6156 u119 119),Z1911,Z1911⟩,⟨(R u113 Z2512 113),(R Z7051 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R Z7515 u89 89),Z3591,Z3591⟩⟩,⟨⟨(R u96 Z1242 96),Z5558,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R Z6340 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7184 u74 74) u119 119),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4720,(R Z7700 u89 89),Z4720,Z4720⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5069,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),(R Z5745 u126 126),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2237,Z6644,Z2237,Z2237⟩,⟨Z3075,Z7313,Z3075,Z3075⟩⟩,⟨⟨Z695,Z5253,Z695,Z695⟩,⟨(R (R Z1762 u66 66) u114 114),Z5870,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2385 112),(R Z6948 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7435 u77 77) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u68 Z1031 68),Z5440,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1948,(R Z6212 u74 74),Z1948,Z1948⟩,⟨Z2648,(R (R Z7078 u77 77) u119 119),Z2648,Z2648⟩,⟨Z3675,Z7531,Z3675,Z3675⟩⟩,⟨⟨Z1330,Z5581,Z1330,Z1330⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6375,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2890 u119 119),(R (R Z7204 u74 74) u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z4767,(R Z7716 u89 89),Z4767,Z4767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4783,(R Z7725 u89 89),(R u65 Z32 65)⟩,⟨(R Z1355 u89 89),(R Z5586 u126 126),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2112,(R Z6386 u119 119),Z2112,Z2112⟩,⟨(R u113 Z2927 113),(R Z7209 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z377,Z5083,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z5750 u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z6664,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3092,(R Z7343 u89 89),Z3092,Z3092⟩⟩,⟨⟨Z735,Z5261,Z735,Z735⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5922,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2403 48),Z6953,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R (R Z7440 u77 77) u89 89) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5460,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1956,(R Z6228 u74 74),Z1956,Z1956⟩,⟨Z2659,Z7086,Z2659,Z2659⟩,⟨Z3710,Z7536,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4867,Z7745,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u83 Z1406 83),Z5653,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2145,(R (R Z6520 u89 89) u119 119),Z2145,Z2145⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z7249 u74 74),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨Z512,Z5133,Z512,Z512⟩,⟨(R u96 Z1601 96),(R Z5788 u126 126),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z6708,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,Z7362,Z3147,Z3147⟩⟩,⟨⟨(R Z773 u77 77),Z5291,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1843 u4 4),Z6062,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2437 112),(R Z6997 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,(R (R Z7457 u77 77) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R Z1142 u85 85),Z5498,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1978,Z6288,Z1978,Z1978⟩,⟨(R u113 Z2724 113),(R Z7126 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3832,Z7552,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z282,Z4916,(R Z7772 u119 119),Z282⟩,⟨(R u96 Z1452 96),Z5701,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),Z6568,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3030,(R Z7267 u74 74),Z3030,Z3030⟩⟩,⟨⟨(R Z560 u67 67),Z5167,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1645 96),Z5825,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2319,(R (R Z6906 u74 74) u89 89),Z2319,Z2319⟩,⟨Z3180,Z7378,Z3180,Z3180⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5337,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1873,(R Z6112 u77 77),Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z7029,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,(R Z7480 u77 77),Z3531,Z3531⟩⟩,⟨⟨(R u32 Z1215 32),Z5537,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,(R Z6322 u77 77),Z2021,Z2021⟩,⟨(R (R Z2782 u114 114) u126 126),Z7158,(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,⟨Z3881,(R Z7689 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z329,Z5057,(R Z7819 u119 119),Z329⟩,⟨(R (R Z1514 u85 85) u89 89),Z5727,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2223,(R Z6614 u119 119),Z2223,Z2223⟩,⟨Z3052,(R Z7300 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5217,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),Z6930,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3236,(R Z7401 u77 77),Z3236,Z3236⟩⟩,⟨⟨(R u83 Z1016 83),Z5414,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1922,(R (R Z6174 u74 74) u77 77),Z1922,Z1922⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z7060,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3617,(R Z7520 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z5564 u126 126),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2061 112),(R Z6360 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2846,(R (R (R Z7191 u74 74) u77 77) u89 89),Z2846,Z2846⟩,⟨Z4743,(R Z7705 u89 89),Z4743,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4808,(R Z7732 u89 89),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1359 u74 74),(R Z5606 u126 126),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2125,Z6392,Z2125,Z2125⟩,⟨(R Z2942 u89 89),(R Z7214 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u68 Z385 68),Z5097,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1573 32),(R Z5759 u126 126),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),(R Z6676 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3103,(R Z7347 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z739,Z5265,Z739,Z739⟩,⟨Z1796,Z5942,Z1796,Z1796⟩,⟨(R u48 Z2408 48),Z6957,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z7444 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1101 21),Z5473,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1962,(R Z6236 u77 77),Z1962,Z1962⟩,⟨Z2664,(R Z7091 u119 119),Z2664,Z2664⟩,⟨Z3758,Z7540,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4879,(R Z7755 u119 119),(R u65 Z233 65)⟩,⟨(R u32 Z1420 32),Z5660,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2155,(R Z6532 u89 89),Z2155,Z2155⟩,⟨Z2999,(R (R Z7253 u74 74) u119 119),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5142,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1605 96),Z5795,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2304,Z6885,Z2304,Z2304⟩,⟨(R Z3154 u126 126),(R Z7366 u119 119),(R Z3154 u126 126),(R Z3154 u126 126)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5303,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1847,Z6076,Z1847,Z1847⟩,⟨(R u48 Z2461 48),Z7001,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3455,(R Z7468 u77 77),Z3455,Z3455⟩⟩,⟨⟨(R Z1146 u85 85),Z5503,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1990,(R Z6296 u77 77),Z1990,Z1990⟩,⟨Z2749,Z7130,Z2749,Z2749⟩,⟨Z3861,Z7556,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z289,Z4936,(R Z7783 u119 119),Z289⟩,⟨Z1466,Z5706,Z1466,Z1466⟩,⟨Z2191,Z6580,Z2191,Z2191⟩,⟨Z3037,(R Z7271 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z569,Z5179,Z569,Z569⟩,⟨(R u96 Z1649 96),Z5832,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,(R Z6910 u74 74),Z2332,Z2332⟩,⟨Z3211,Z7386,Z3211,Z3211⟩⟩,⟨⟨(R u83 Z967 83),Z5372,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6132,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2481 112),(R Z7039 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3543,(R (R Z7485 u77 77) u119 119),Z3543,Z3543⟩⟩,⟨⟨(R u32 Z1221 32),Z5541,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),(R Z6328 u77 77),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2795,(R Z7169 u119 119),Z2795,Z2795⟩,⟨Z4124,(R (R Z7693 u89 89) u119 119),Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z340,Z5062,(R Z7851 u119 119),Z340⟩,⟨(R u32 Z1520 32),Z5733,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,Z6628,Z2228,Z2228⟩,⟨Z3060,(R Z7304 u77 77),Z3060,Z3060⟩⟩,⟨⟨Z676,Z5227,Z676,Z676⟩,⟨(R u2 Z1725 2),(R Z5862 u126 126),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2361 48),(R Z6937 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,(R Z7405 u77 77),Z3260,Z3260⟩⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z5427,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z1929,(R (R Z6192 u74 74) u89 89),Z1929,Z1929⟩,⟨(R u113 Z2615 113),(R Z7068 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3652,Z7524,Z3652,Z3652⟩⟩,⟨⟨Z1311,Z5574,Z1311,Z1311⟩,⟨(R u112 Z2070 112),Z6365,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2856,(R (R Z7195 u74 74) u77 77),Z2856,Z2856⟩,⟨Z4756,(R Z7709 u89 89),Z4756,Z4756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u4 4),Z4822,Z7736,(R (R u2 Z61 2) u4 4)⟩,⟨Z1376,Z5635,Z1376,Z1376⟩,⟨Z2133,(R Z6496 u89 89),Z2133,Z2133⟩,⟨Z2962,(R (R Z7241 u74 74) u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z447 65),Z5110,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1577 32),Z5767,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),Z6686,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,(R Z7351 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z743,Z5276,Z743,Z743⟩,⟨(R Z1815 u67 67),Z6032,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2429 112),(R Z6984 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,(R (R Z7449 u77 77) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z1121,Z5478,Z1121,Z1121⟩,⟨Z1968,Z6268,Z1968,Z1968⟩,⟨Z2674,(R Z7118 u89 89),Z2674,Z2674⟩,⟨Z3762,Z7544,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4898,Z7761,(R u2 Z259 2)⟩,⟨(R u32 Z1431 32),Z5674,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6540,Z2164,Z2164⟩,⟨Z3018,(R Z7257 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z544,(R Z5146 u126 126),Z544,Z544⟩,⟨(R u32 Z1628 32),Z5810,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2309,Z6895,Z2309,Z2309⟩,⟨Z3163,Z7370,Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5307,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u68 Z1854 68),Z6092,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2467 48),(R Z7005 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3462,(R Z7472 u77 77),Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1163 21),(R Z5508 u126 126),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1997,(R Z6310 u77 77),Z1997,Z1997⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7136,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3873,Z7560,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5001,(R Z7791 u119 119),(R Z296 u66 66)⟩,⟨(R u21 Z1480 21),Z5714,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2202,(R Z6588 u119 119),Z2202,Z2202⟩,⟨Z3044,(R (R Z7279 u74 74) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R Z591 u4 4),Z5186,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1653 96),(R Z5837 u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2342,(R Z6915 u74 74),Z2342,Z2342⟩,⟨Z3225,Z7390,Z3225,Z3225⟩⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z5389,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1905,Z6144,Z1905,Z1905⟩,⟨(R u112 Z2485 112),(R Z7045 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3578,(R Z7512 u89 89),Z3578,Z3578⟩⟩,⟨⟨(R u96 Z1236 96),Z5550,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),(R (R Z6334 u77 77) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7178 u74 74),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4596,(R Z7697 u89 89),Z4596,Z4596⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5066,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1531 32),Z5742,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,(R Z6638 u119 119),Z2232,Z2232⟩,⟨Z3068,Z7310,Z3068,Z3068⟩⟩,⟨⟨Z680,Z5236,Z680,Z680⟩,⟨Z1749,Z5867,Z1749,Z1749⟩,⟨(R u112 Z2375 112),(R Z6943 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7409 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z5434,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨Z1934,(R Z6202 u74 74),Z1934,Z1934⟩,⟨Z2645,(R Z7074 u77 77),Z2645,Z2645⟩,⟨Z3658,Z7528,Z3658,Z3658⟩⟩,⟨⟨Z1317,Z5578,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z6372,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2879,(R (R Z7199 u74 74) u77 77),Z2879,Z2879⟩,⟨Z4763,(R Z7713 u89 89),Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4851,Z7740,(R u68 Z187 68)⟩,⟨(R u83 Z1394 83),Z5647,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2138,(R Z6512 u89 89),Z2138,Z2138⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7245 u74 74) u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z472,Z5122,Z472,Z472⟩,⟨(R u32 Z1581 32),Z5782,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R Z6696 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7357,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z748,Z5284,Z748,Z748⟩,⟨Z1824,(R Z6042 u77 77),Z1824,Z1824⟩,⟨(R u112 Z2433 112),(R (R Z6988 u89 89) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z7453 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z1138,(R Z5486 u126 126),Z1138,Z1138⟩,⟨Z1972,Z6276,Z1972,Z1972⟩,⟨(R Z2678 u114 114),(R Z7122 u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3828,(R Z7548 u119 119),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z267,Z4902,Z7768,Z267⟩,⟨(R u96 Z1445 96),Z5692,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,(R Z6554 u119 119),Z2170,Z2170⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7262 u74 74),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z551,Z5160,Z551,Z551⟩,⟨(R u32 Z1638 32),(R Z5814 u126 126),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2313,Z6900,Z2313,Z2313⟩,⟨Z3167,Z7374,Z3167,Z3167⟩⟩,⟨⟨Z883,(R Z5312 u126 126),Z883,Z883⟩,⟨(R u68 Z1860 68),(R Z6102 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2473 112),Z7014,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R Z7476 u77 77),Z3512,Z3512⟩⟩,⟨⟨(R u83 Z1191 83),Z5526,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2010,(R Z6314 u77 77),Z2010,Z2010⟩,⟨Z2764,Z7140,Z2764,Z2764⟩,⟨Z3877,Z7564,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z309,Z5035,Z7796,Z309⟩,⟨Z1485,Z5721,Z1485,Z1485⟩,⟨Z2208,Z6602,Z2208,Z2208⟩,⟨Z3048,(R Z7293 u77 77),Z3048,Z3048⟩⟩,⟨⟨Z621,Z5197,Z621,Z621⟩,⟨(R u96 Z1657 96),Z5849,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2346 u77 77),Z6923,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3232,Z7395,Z3232,Z3232⟩⟩,⟨⟨Z1002,Z5404,Z1002,Z1002⟩,⟨Z1912,Z6160,Z1912,Z1912⟩,⟨(R u113 Z2513 113),(R Z7052 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3593,(R Z7516 u89 89),Z3593,Z3593⟩⟩,⟨⟨(R u96 Z1245 96),Z5560,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6342 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,(R Z7185 u74 74),Z2840,Z2840⟩,⟨(R Z4724 u126 126),(R (R Z7701 u89 89) u119 119),(R Z4724 u126 126),(R Z4724 u126 126)⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5070,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1535 32),Z5746,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2238,Z6648,Z2238,Z2238⟩,⟨Z3077,Z7314,Z3077,Z3077⟩⟩,⟨⟨Z697,Z5257,Z697,Z697⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5871 u126 126),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2387 112),Z6949,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7436 u77 77) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1044 21),Z5453,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1950,(R Z6216 u74 74),Z1950,Z1950⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7079 u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3677,Z7532,Z3677,Z3677⟩⟩,⟨⟨Z1333,(R Z5582 u126 126),Z1333,Z1333⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6376,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2891 u119 119),(R Z7205 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z4773,(R Z7717 u89 89),Z4773,Z4773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4800,(R Z7726 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5597,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2113,(R Z6388 u119 119),Z2113,Z2113⟩,⟨(R u113 Z2930 113),(R Z7210 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z378 u4 4),Z5087,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1557 96),Z5751,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2248 48),Z6668,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3093,(R Z7344 u89 89),Z3093,Z3093⟩⟩,⟨⟨Z736,Z5262,Z736,Z736⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5930,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2404 48),Z6954,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3334,(R (R Z7441 u77 77) u89 89),Z3334,Z3334⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5462 u126 126),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1957,(R Z6230 u74 74),Z1957,Z1957⟩,⟨Z2660,Z7088,Z2660,Z2660⟩,⟨Z3733,Z7537,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4871,Z7746,(R u68 (R Z193 u66 66) 68)⟩,⟨(R Z1409 u89 89),Z5657,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2146,(R Z6524 u89 89),Z2146,Z2146⟩,⟨(R Z2996 u114 114),(R Z7250 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z518,Z5137,Z518,Z518⟩,⟨(R u96 Z1602 96),Z5791,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6710,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,Z7363,Z3151,Z3151⟩⟩,⟨⟨(R Z774 u77 77),Z5293,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1844 u4 4),Z6064,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2456 48),Z6998,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3451,(R Z7458 u77 77),Z3451,Z3451⟩⟩,⟨⟨(R Z1143 u85 85),Z5499,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1980,Z6290,Z1980,Z1980⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7127 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3858,(R Z7553 u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z283,Z4920,Z7775,Z283⟩,⟨(R u96 Z1456 96),Z5702,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),Z6570,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3031,(R (R Z7268 u74 74) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R Z562 u67 67),Z5171,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1646 96),Z5827,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2326,(R Z6907 u74 74),Z2326,Z2326⟩,⟨Z3181,Z7381,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5362,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6114,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u112 Z2478 112),(R Z7032 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3533,(R Z7481 u77 77),Z3533,Z3533⟩⟩,⟨⟨(R u32 Z1216 32),Z5538,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2024 u119 119),(R Z6324 u77 77),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2783 u114 114),Z7161,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3882,(R Z7690 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z330,Z5058,Z7825,Z330⟩,⟨(R (R Z1516 u77 77) u85 85),Z5728,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2224,(R Z6616 u119 119),Z2224,Z2224⟩,⟨Z3054,(R Z7301 u77 77),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z5220 u126 126),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5858 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),(R Z6932 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3249,(R Z7402 u77 77),Z3249,Z3249⟩⟩,⟨⟨(R u83 Z1017 83),(R Z5417 u126 126),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1923,(R (R Z6176 u74 74) u77 77),Z1923,Z1923⟩,⟨(R u113 Z2603 113),(R Z7064 u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7521 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5565,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2064 112),Z6361,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2847,(R (R Z7192 u74 74) u77 77),Z2847,Z2847⟩,⟨Z4750,(R Z7706 u89 89),Z4750,Z4750⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z4811 u126 126),Z7733,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1360,Z5607,Z1360,Z1360⟩,⟨Z2128,Z6396,Z2128,Z2128⟩,⟨Z2946,(R (R Z7238 u74 74) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z386 68),(R Z5100 u126 126),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1574 32),Z5760,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z6680,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,(R Z7348 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z740,(R Z5266 u126 126),Z740,Z740⟩,⟨Z1797,Z5943,Z1797,Z1797⟩,⟨(R u48 Z2409 48),Z6958,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,(R Z7446 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1102 21),Z5475,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1963,Z6240,Z1963,Z1963⟩,⟨Z2671,Z7092,Z2671,Z2671⟩,⟨Z3759,Z7541,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4882,Z7757,(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1425 32),(R Z5661 u126 126),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2156,Z6533,Z2156,Z2156⟩,⟨Z3005,(R Z7254 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z539,Z5143,Z539,Z539⟩,⟨(R u96 Z1606 96),Z5801,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,Z6887,Z2306,Z2306⟩,⟨(R Z3155 u126 126),Z7367,(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5304,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1848 68),Z6080,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2462 48),Z7002,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3456,(R Z7469 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z1147,Z5505,Z1147,Z1147⟩,⟨Z1991,(R (R Z6306 u77 77) u89 89),Z1991,Z1991⟩,⟨Z2750,Z7132,Z2750,Z2750⟩,⟨Z3862,(R Z7557 u119 119),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z293,Z4957,Z7785,Z293⟩,⟨(R u21 Z1471 21),(R Z5707 u126 126),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2192,Z6582,Z2192,Z2192⟩,⟨Z3041,(R Z7273 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R Z586 u4 4),Z5183,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1650 96),(R Z5833 u126 126),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2333,(R Z6912 u74 74),Z2333,Z2333⟩,⟨Z3222,Z7387,Z3222,Z3222⟩⟩,⟨⟨(R u83 Z969 83),Z5374,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1899,Z6134,Z1899,Z1899⟩,⟨(R u112 Z2482 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,(R Z7486 u77 77),Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1229 96),Z5543,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),(R Z6330 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2796,(R (R Z7173 u74 74) u77 77),Z2796,Z2796⟩,⟨Z4212,(R Z7694 u89 89),Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z341,Z5063,Z341,Z341⟩,⟨(R u32 Z1521 32),Z5737,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,Z6632,Z2229,Z2229⟩,⟨Z3061,(R Z7305 u77 77),Z3061,Z3061⟩⟩,⟨⟨Z677,Z5230,Z677,Z677⟩,⟨(R u2 Z1727 2),(R Z5864 u126 126),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2362 48),(R Z6939 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3261 u119 119),(R Z7406 u77 77),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u83 Z1022 83),(R Z5429 u126 126),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1930,(R Z6194 u74 74),Z1930,Z1930⟩,⟨(R u113 (R u83 Z2616 83) 113),(R (R Z7071 u77 77) u89 89),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3653,Z7525,Z3653,Z3653⟩⟩,⟨⟨Z1314,(R Z5575 u126 126),Z1314,Z1314⟩,⟨(R u112 Z2071 112),Z6367,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,(R (R Z7196 u74 74) u77 77),Z2864,Z2864⟩,⟨Z4757,(R Z7710 u89 89),Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4825,(R Z7737 u119 119),(R u68 Z184 68)⟩,⟨(R Z1382 u19 19),Z5640,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2134,(R Z6500 u89 89),Z2134,Z2134⟩,⟨Z2965,(R (R Z7242 u74 74) u89 89),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z5111,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u32 Z1578 32),Z5775,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),Z6688,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,(R Z7352 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z745,Z5280,Z745,Z745⟩,⟨(R Z1817 u67 67),(R Z6034 u74 74),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2430 112),(R Z6985 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,(R Z7450 u77 77),Z3395,Z3395⟩⟩,⟨⟨Z1133,(R Z5479 u126 126),Z1133,Z1133⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R Z2675 u114 114),(R Z7119 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3763,Z7545,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z261,(R Z4899 u126 126),Z7762,Z261⟩,⟨(R u32 Z1432 32),Z5679,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z6544,Z2165,Z2165⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7258 u74 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z545,Z5147,Z545,Z545⟩,⟨(R u32 Z1629 32),Z5811,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2310,Z6896,Z2310,Z2310⟩,⟨Z3164,Z7371,Z3164,Z3164⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5308 u126 126),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,Z6096,Z1856,Z1856⟩,⟨(R u48 Z2468 48),Z7006,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3465,(R Z7473 u77 77),Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1164 21),Z5518,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1999,(R Z6311 u77 77),Z1999,Z1999⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7137,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3874,(R Z7561 u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5007,(R Z7792 u119 119),(R Z299 u66 66)⟩,⟨(R u21 Z1481 21),(R Z5715 u126 126),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2203,Z6592,Z2203,Z2203⟩,⟨Z3045,(R Z7285 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R u68 Z599 68),Z5189,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1654 96),Z5846,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2343 u77 77),(R Z6916 u74 74),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3226,Z7391,Z3226,Z3226⟩⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5391,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1906,Z6148,Z1906,Z1906⟩,⟨(R u112 Z2487 112),(R Z7047 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3579,(R Z7513 u89 89),Z3579,Z3579⟩⟩,⟨⟨(R u96 Z1238 96),Z5551,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R (R Z6336 u77 77) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7179 u74 74),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4620,(R Z7698 u89 89),Z4620,Z4620⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5067,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1532 32),Z5743,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2235,(R Z6639 u119 119),Z2235,Z2235⟩,⟨Z3073,Z7311,Z3073,Z3073⟩⟩,⟨⟨Z690,Z5242,Z690,Z690⟩,⟨(R Z1759 u114 114),(R Z5868 u126 126),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2376 112),(R Z6944 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7410 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u68 Z1027 68),Z5436,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1937,(R Z6204 u74 74),Z1937,Z1937⟩,⟨Z2646,(R Z7075 u77 77),Z2646,Z2646⟩,⟨Z3660,Z7529,Z3660,Z3660⟩⟩,⟨⟨Z1324,(R Z5579 u126 126),Z1324,Z1324⟩,⟨Z2083,Z6373,Z2083,Z2083⟩,⟨(R Z2887 u119 119),(R (R Z7200 u74 74) u77 77),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z4764,(R (R Z7714 u89 89) u119 119),Z4764,Z4764⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4854,Z7741,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u83 Z1395 83),Z5649,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2139,(R Z6516 u89 89),Z2139,Z2139⟩,⟨Z2982,(R (R Z7246 u74 74) u89 89),Z2982,Z2982⟩⟩,⟨⟨Z475,Z5126,Z475,Z475⟩,⟨(R u32 Z1582 32),(R Z5784 u126 126),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z6698 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7358 u119 119),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z749,Z5287,Z749,Z749⟩,⟨Z1826,(R Z6044 u77 77),Z1826,Z1826⟩,⟨(R u112 Z2434 112),(R Z6991 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R Z7454 u77 77),Z3434,Z3434⟩⟩,⟨⟨Z1139,Z5487,Z1139,Z1139⟩,⟨Z1974,(R Z6278 u119 119),Z1974,Z1974⟩,⟨(R Z2680 u114 114),(R Z7123 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3829,Z7549,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z276,(R Z4903 u126 126),Z7769,Z276⟩,⟨(R u96 Z1446 96),Z5694,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,(R Z6556 u119 119),Z2176,Z2176⟩,⟨Z3026,(R Z7263 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z554,Z5161,Z554,Z554⟩,⟨(R u32 Z1642 32),Z5815,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2314,(R Z6901 u74 74),Z2314,Z2314⟩,⟨Z3175,Z7375,Z3175,Z3175⟩⟩,⟨⟨(R u2 Z900 2),Z5330,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u68 Z1863 68),(R Z6104 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2474 112),(R Z7018 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,(R Z7477 u77 77),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5529,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2014,(R Z6316 u77 77),Z2014,Z2014⟩,⟨Z2770,Z7143,Z2770,Z2770⟩,⟨Z3878,Z7565,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z310,Z5050,Z7810,Z310⟩,⟨(R u21 Z1486 21),Z5722,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2209,Z6604,Z2209,Z2209⟩,⟨Z3049,(R (R Z7296 u77 77) u89 89),Z3049,Z3049⟩⟩,⟨⟨Z622,Z5203,Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z5852 u126 126),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2347 u77 77),Z6925,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3233,Z7396,Z3233,Z3233⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5405,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1918,Z6164,Z1918,Z1918⟩,⟨(R u113 Z2515 113),(R Z7053 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R Z7517 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u96 Z1247 96),Z5561,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6344 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2841,(R Z7186 u74 74),Z2841,Z2841⟩,⟨(R Z4732 u126 126),(R Z7702 u89 89),(R Z4732 u126 126),(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨Z353,(R Z5071 u126 126),Z353,Z353⟩,⟨(R u96 Z1546 96),Z5747,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2239,Z6652,Z2239,Z2239⟩,⟨Z3078,(R Z7316 u119 119),Z3078,Z3078⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5258,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1765,(R Z5872 u126 126),Z1765,Z1765⟩,⟨(R u112 Z2389 112),Z6950,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7437 u77 77) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5455,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1951,(R (R Z6217 u74 74) u119 119),Z1951,Z1951⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7080 u77 77),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3680,Z7533,Z3680,Z3680⟩⟩,⟨⟨Z1348,Z5583,Z1348,Z1348⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6377,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2892,(R Z7206 u74 74),Z2892,Z2892⟩,⟨Z4779,(R Z7718 u89 89),Z4779,Z4779⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35858 ok35858)
