import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38163 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359055) (lf 84671790792716) (lf 90117)) (node (lf 819750800968704134) (lf 6715371526736136437776) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027399367) (lf 7822230227550390878248) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441399271468) (lf 1157560353560641548) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 112710479126669) (lf 3244411) (lf 111060204470286) (lf 112710479126669)) (node (lf 105015105872015) (lf 6862972505321892069400) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 8043618181331607306286) (lf 5436416017) (lf 5436416017)) (node (lf 9372063017957968363734) (lf 1098966830100152346) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12147990681) (lf 810734798842003486) (lf 9002920919765170602010) (lf 12147990681)) (node (lf 8120639541) (lf 8043492070646436053020) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 7822320309438543102010) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105473) (lf 17248600134) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186381) (lf 1144014369366499382) (lf 9076897071433748742214) (lf 103914386186381)) (node (lf 17114325175) (lf 6641611579735509680158) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 9150666042126304673878) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 693629111150755848) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 7453376395475658784780) (lf 13356032135)) (node (lf 97318121824421) (lf 9298275985030361579536) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175202411205714526218) (lf 7822257249148155150376) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140753663492272) (lf 1044923633766301710) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 9961448981879765196810) (lf 702640709056036880) (lf 747687700647411734) (lf 9961448981879765196810)) (node (lf 11879686289) (lf 7379517368183718068248) (lf 11879686289) (lf 11879686289)) (node (lf 1531287651155116117) (lf 9150548926545760272430) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136905641238745) (lf 141298250907684) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1252047979033116695) (lf 1134993975838007326) (lf 108862657576996) (lf 1252047979033116695)) (node (lf 67623924949019) (lf 9297915703657241051164) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126020867820175514) (lf 9371927876426256826426) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3285391) (lf 1098989370558283850) (lf 3285391) (lf 3285391))) (node (node (lf 122606218076303) (lf 1080977167783411747) (lf 16375513196) (lf 122606218076303)) (node (lf 2105535) (lf 8855256897381701435422) (lf 2105535) (lf 2105535)) (node (lf 1892581) (lf 17247862817) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 9224119709167897591816) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92919001325703) (lf 3178861) (lf 9076897039547911536652) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 6862900447727854010392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14832738507) (lf 7896134297435675148328) (lf 14832738507) (lf 14832738507)) (node (lf 136905641320629) (lf 17247387670) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 927837190414786694) (lf 954842291477438480) (lf 1126008766681628694) (lf 927837190414786694)) (node (lf 11363716799950966136882) (lf 7896107267041817853976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248573974) (lf 9298059832039456702516) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1144052860663513306) (lf 17248337958) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50029725442059) (lf 1080958476085649452) (lf 137450094542886) (lf 50029725442059)) (node (lf 4094074909) (lf 9150422815860589019164) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 9372081006510169096264) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 127554154233960) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 1135039055815114787) (lf 1319057) (lf 1319057)) (node (lf 15369674953) (lf 7896107270340352737310) (lf 15369674953) (lf 15369674953)) (node (lf 1108013067185733798) (lf 17248092168) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3326259) (lf 9002920909869565952008) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033287691) (lf 3162487) (lf 9002704740385986658318) (lf 5033287691)) (node (lf 11879686285) (lf 7379454317788934766616) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 9372080988917983051816) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511223) (lf 141304022384662) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697059469) (lf 711654505380560924) (lf 7453223280784909303834) (lf 114908697059469)) (node (lf 65425170161687) (lf 8043744270026546003992) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901705) (lf 9371846809433940754486) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975676) (lf 1056818) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 837756402579759250) (lf 918833285130903604) (lf 16509747250) (lf 837756402579759250)) (node (lf 4228341815) (lf 6641584558137745408030) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 9298122896727891165262) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 1157562559697469558) (lf 3227927) (lf 3227927))) (node (node (lf 125356406538405) (lf 9150269686876188377104) (lf 125356406538405) (lf 125356406538405)) (node (lf 127007083520135) (lf 9371927861033094037534) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803241) (lf 1157509776025010188) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 7305550241306580729868) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 738667308058443788) (lf 548875)) (node (lf 1035927981531652230) (lf 7379481334988652527632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 9150395800859894513704) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523472943) (lf 738678859104550926) (lf 8523472943) (lf 8523472943))) (node (node (lf 112160656195725) (lf 3416479) (lf 9224281842053018107918) (lf 112160656195725)) (node (lf 7583703087) (lf 7822203197156533583896) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 7600959373956556062766) (lf 14027448521) (lf 14027448521)) (node (lf 9372063017957162926262) (lf 1157562553523453978) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 98966516727954) (lf 900806791724818462) (lf 135250265948186) (lf 98966516727954)) (node (lf 12416639157) (lf 9371657643955939688476) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770185242) (lf 8043699252721969889338) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1056881) (lf 1098987171535028294) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 981894675969933379) (lf 134153975529546) (lf 1302559)) (node (lf 9371806279240076607646) (lf 8043564129339985739806) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826977) (lf 9372081014206750490710) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 1125974681820774408) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541129293829) (lf 3539297) (lf 9002902897670079692812) (lf 22541129293829)) (node (lf 97318121824393) (lf 6420169582758764707864) (lf 97318121824393) (lf 97318121824393)) (node (lf 119860593524939) (lf 7600959370658021179432) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577896691) (lf 1098966829294845966) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365063) (lf 756683906732064784) (lf 1044926379994693654) (lf 87420906365063)) (node (lf 16174686353) (lf 7896026202248525037592) (lf 16174686353) (lf 16174686353)) (node (lf 1777877) (lf 9298239972726016966702) (lf 1777877) (lf 1777877)) (node (lf 9445854497302006923448) (lf 1157560355171254308) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573028833030774806) (lf 783718698635870248) (lf 11006738468) (lf 10330573028833030774806)) (node (lf 12685107355) (lf 6862972507520915324956) (lf 12685107355) (lf 12685107355)) (node (lf 6241869901) (lf 9371864833728054919240) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 15570575464) (lf 3350935) (lf 3350935))) (node (node (lf 999887088878043278) (lf 1144027563506122819) (lf 137455329034356) (lf 999887088878043278)) (node (lf 2105533) (lf 7527109338470707314718) (lf 2105533) (lf 2105533)) (node (lf 16443580645) (lf 725157614459142152) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 74774038855688) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187435657) (lf 3342701) (lf 891790796242731022) (lf 110511187435657)) (node (lf 12550791341) (lf 7822131139562495524888) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 7896161319033439420456) (lf 14832738445) (lf 14832738445)) (node (lf 136905641074869) (lf 141300800765974) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 1080943082922598416) (lf 1107996566926999574) (lf 9346855575561)) (node (lf 12685058213) (lf 9298059816646293913624) (lf 12685058213) (lf 12685058213)) (node (lf 122060287959238) (lf 9298239976024551850036) (lf 122060287959238) (lf 122060287959238)) (node (lf 1144052310303523002) (lf 141298385125414) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10404368998033204142090) (lf 810743593928343587) (lf 108858899480626) (lf 10404368998033204142090)) (node (lf 8389107741) (lf 9150485866255372320796) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 9298122895628379537484) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 1108013062487457896) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1135043453861691459) (lf 1351717) (lf 1351717)) (node (lf 15302492360) (lf 7896125284738862252062) (lf 15302492360) (lf 15302492360)) (node (lf 62129453998121) (lf 141296371859464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 9127690248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 15944059559941) (lf 3277175) (lf 91268994875406) (lf 15944059559941)) (node (lf 846773498580074636) (lf 7895963151853741735960) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8191291231262545068174) (lf 9371783753541599313964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1684412239320891446) (lf 88521021210650) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6493974569610265067656) (lf 783712101566103580) (lf 7305658335394219212826) (lf 6493974569610265067656)) (node (lf 135802505322663) (lf 9372026936926361485336) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 9150512902146787754038) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 10805411890) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952621714) (lf 1135006070465912884) (lf 1108019656671526962) (lf 981886983952621714)) (node (lf 4228309039) (lf 7527028273677414498334) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 9150666037728258162766) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 76974940848136) (lf 3375385) (lf 3375385))) (node (node (lf 10846928735012546469922) (lf 6715317483540607893520) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035945575865450695) (lf 7379472340983537303592) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579048063144) (lf 747686058225090572) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342663) (lf 639588120148426764) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 872488965) (lf 3539287) (lf 9076536751577721241612) (lf 872488965)) (node (lf 57727112241189) (lf 9371765723749927010320) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 7822239234749645635624) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740366983214) (lf 88520215904270) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 1171471) (lf 3539325) (lf 135249460641806) (lf 1171471)) (node (lf 3288670225) (lf 9150368770466037219352) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 8855337970971087274030) (lf 16174948557) (lf 16174948557)) (node (lf 66528306077785) (lf 141298250432548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 116560313417880) (lf 963857187447529502) (lf 7305658340891777351716) (lf 116560313417880)) (node (lf 12416622761) (lf 6715371533333206204444) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 9371873833230728282170) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 1126008769299300422) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 1144024264971190339) (lf 9003056054142271029322) (lf 34636696870927)) (node (lf 499769) (lf 7600869293167915466782) (lf 499769) (lf 499769)) (node (lf 1810593) (lf 9372081016405773746266) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 7305604282303086018568) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3260771) (lf 9076707888363561631756) (lf 22541666230281)) (node (lf 97318121808009) (lf 7600761203478323494936) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 8855337967672552390696) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 1157562552718147598) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 810727102260609040) (lf 409622) (lf 113810124972175)) (node (lf 1378133375302656034) (lf 9297978751853001097240) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1761367) (lf 9372080992216517935150) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 141298384650278) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14563877001) (lf 1080956277062393896) (lf 11140481062) (lf 14563877001)) (node (lf 16845856923) (lf 7896026204447548293148) (lf 16845856923) (lf 16845856923)) (node (lf 8389369941) (lf 9298113886230101524552) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 16375513121) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1080981565829988419) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 8043618172535514284062) (lf 1450145) (lf 1450145)) (node (lf 16443547813) (lf 725164211529007112) (lf 16443547813) (lf 16443547813)) (node (lf 3440941) (lf 108860778528776) (lf 3440941) (lf 3440941)))) (node (node (node (lf 900803498022609030) (lf 3309935) (lf 1107963581577740302) (lf 900803498022609030)) (node (lf 1523886) (lf 9150296712871999160344) (lf 1523886) (lf 1523886)) (node (lf 43435743043599) (lf 9150548923247225389096) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513108) (lf 141302814277654) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361882121) (lf 1134986279256350736) (lf 16509747222) (lf 44531361882121)) (node (lf 31339772796951) (lf 7822347312344609701912) (lf 31339772796951) (lf 31339772796951)) (node (lf 135254830145734) (lf 7896044233139708969014) (lf 135254830145734) (lf 135254830145734)) (node (lf 68727329366077) (lf 1157560355305472038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120407194837147) (lf 963865983540641827) (lf 1044946171204288562) (lf 120407194837147)) (node (lf 16980091067) (lf 8855419025868775440412) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 9150666036628746534988) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 134151224066156) (lf 3326223) (lf 3326223))) (node (node (lf 10773132748219717271556) (lf 5829855753602429288464) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1468216364308684866) (lf 7896134291938117009438) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1621357445551554600) (lf 1157560353292206088) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375425) (lf 9003056017858387312648) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217707533) (lf 3408249) (lf 1044913185855258638) (lf 42334217707533)) (node (lf 3154436111) (lf 9297915701458217795608) (lf 3154436111) (lf 3154436111)) (node (lf 999912930287337614) (lf 9371927868729675431980) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140204444672215) (lf 1157536165243994138) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7674638256168252833928) (lf 963856087936163868) (lf 1044919782925025306) (lf 7674638256168252833928)) (node (lf 135252279746726) (lf 6346391615862070296604) (lf 135252279746726) (lf 135252279746726)) (node (lf 16711885013) (lf 9150548930943806783542) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 135250735710258) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10478020867438799962124) (lf 963870381587218467) (lf 9224281872839343685702) (lf 10478020867438799962124)) (node (lf 8523341871) (lf 8043537107742221467678) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 9372062995410194464846) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 9224002615577585745928) (lf 3490073) (lf 3490073))) (node (node (lf 100617059377319) (lf 6715326490739862650896) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442438) (lf 7379481348182792060968) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150666052578913616040) (lf 10805673996) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195211) (lf 9395421196) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 11208302727) (lf 3539291) (lf 891789696731332620) (lf 11208302727)) (node (lf 57727112224777) (lf 9150485859658302554128) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 9150404808059149271080) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584194641) (lf 909815644944941070) (lf 7584194641) (lf 7584194641))) (node (node (lf 43433863553039) (lf 3473791) (lf 1107963581578444814) (lf 43433863553039)) (node (lf 11879702697) (lf 7379508360984463310872) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 7896134300734210031662) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955257345633878072) (lf 11007172644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447049751) (lf 1080950779504255006) (lf 891802890870865956) (lf 47832447049751)) (node (lf 16711622825) (lf 7895963154052764991516) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967399051466) (lf 9371909862027747311674) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3219847) (lf 13557047370) (lf 3219847) (lf 3219847))) (node (node (lf 52228882882575) (lf 1144026463994478627) (lf 15570141288) (lf 52228882882575)) (node (lf 1564861) (lf 7379517371482252951582) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 9372081032898448162936) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 9076491713382424199176) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061028098951421956) (lf 3211625) (lf 135249326424076) (lf 9740061028098951421956)) (node (lf 128104447385737) (lf 6346391613663047041048) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052440094493458444) (lf 8855355982071061905448) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727329169461) (lf 141298250317846) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198697607) (lf 900799095143686160) (lf 1044943972181000214) (lf 113811198697607)) (node (lf 33538661834789) (lf 7896044216647034552344) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426780905495) (lf 8043618184630142189620) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702429936633724986) (lf 1157536166049300518) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1269787) (lf 1144006672785104936) (lf 127554489745446) (lf 1269787)) (node (lf 4094124077) (lf 7822257242551085383708) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 9298239987019668127816) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 16510099574) (lf 3211529) (lf 3211529))) (node (node (lf 270353) (lf 1135026961187029059) (lf 270353) (lf 270353)) (node (lf 581699) (lf 9371783745845017919518) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 88519813251080) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 9076689871766028861448) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 7305604285601620901902) (lf 1006739467)) (node (lf 11068316686594672459788) (lf 6420223625954293252120) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 9298239969427482083368) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298262528114529304756) (lf 141303619682326) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907429036952849072136) (lf 1080947480969371672) (lf 1126027458379579414) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 9150512885654113337368) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 7896107283534492270646) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 141300532297778) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102815008776339) (lf 1116988373153112110) (lf 1126010965704917042) (lf 102815008776339)) (node (lf 12684992669) (lf 9372026939125384740892) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 9372062994310682837068) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 137449758998636) (lf 3457297) (lf 3457297))) (node (node (lf 125906229469349) (lf 7600743184681767469072) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 9371909846634584522782) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608430249) (lf 88520081457164) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506497) (lf 1125974681821478920) (lf 3506497) (lf 3506497)))) (node (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 108861181181966) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 7600833261072361553944) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 7600878309163263246382) (lf 5436448841) (lf 5436448841)) (node (lf 135805995245751) (lf 1044923634571608090) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295441555) (lf 1144000075715338268) (lf 891797395863027738) (lf 14295441555)) (node (lf 3825655861) (lf 7379409283991684235292) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 9150666024534118629430) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118619870) (lf 1157536168196784198) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10478164998020239958028) (lf 1116992771199516707) (lf 135253218738246) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 7379472335485979164702) (lf 12819325087) (lf 12819325087)) (node (lf 1056861) (lf 9372026969911710318676) (lf 1056861) (lf 1056861)) (node (lf 3277083) (lf 78074452492296) (lf 3277083) (lf 3277083))) (node (node (lf 127004935774343) (lf 7600770206279531741200) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 9150368779262130241576) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 141296640294924) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342667) (lf 6051225687487578062860) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 8559982881516640485388) (lf 286725)) (node (lf 1035927981531660455) (lf 7895963147455695224848) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14564270279) (lf 7896017203845363302440) (lf 14564270279) (lf 14564270279)) (node (lf 8523751503) (lf 88520215674894) (lf 8523751503) (lf 8523751503))) (node (node (lf 112711552868493) (lf 3277179) (lf 8560199055398266290190) (lf 112711552868493)) (node (lf 855780697969049742) (lf 7379481339386699038744) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 9297996778346138517550) (lf 7583965201) (lf 7583965201)) (node (lf 9372063017957968363702) (lf 1157559254988521498) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14295474329) (lf 819741997224189982) (lf 127553684439066) (lf 14295474329)) (node (lf 3825541145) (lf 8855148809891132719132) (lf 3825541145) (lf 3825541145)) (node (lf 67626072629275) (lf 7896107285733515526202) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056895) (lf 1044943976006484038) (lf 1056895) (lf 1056895))) (node (node (lf 12684861581) (lf 981886979388497978) (lf 9224480031222948347974) (lf 12684861581)) (node (lf 12819226783) (lf 6715398556030482104350) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 9298239994716249522262) (lf 1827033) (lf 1827033)) (node (lf 3473693) (lf 909801896485765128) (lf 3473693) (lf 3473693)))) (node (node (node (lf 891803995215036551) (lf 3473761) (lf 108861046964236) (lf 891803995215036551)) (node (lf 101716168335525) (lf 9372080975723843518480) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175256454401242972170) (lf 7896044225443127574568) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 140753663295664) (lf 1157552657113350158) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9961593097067841052682) (lf 702640711203520528) (lf 891802890870751254) (lf 9961593097067841052682)) (node (lf 16174686381) (lf 7527091320773662916632) (lf 16174686381) (lf 16174686381)) (node (lf 186924762103893) (lf 9371909855430677545006) (lf 186924762103893) (lf 186924762103893)) (node (lf 9445854497302812360920) (lf 1098968479837356068) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1253401) (lf 1144001175226966046) (lf 8560181053094384680996) (lf 1253401)) (node (lf 11585104751533025091634) (lf 7379472334386467536924) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1126021967331803290) (lf 9372026955618059157562) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293443) (lf 1157559258209747018) (lf 3293443) (lf 3293443))) (node (node (lf 122608365592731) (lf 1080977167783411779) (lf 16509747308) (lf 122608365592731)) (node (lf 1548473) (lf 9150404802561591132190) (lf 1548473) (lf 1548473)) (node (lf 1990885) (lf 141303619682337) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 891787497708077064) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370119) (lf 3244397) (lf 9224479999337111142412) (lf 110511187370119)) (node (lf 8560118005452542083208) (lf 7379409281792660979736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980237) (lf 8855364989270316662824) (lf 13758980237) (lf 13758980237)) (node (lf 139104664576213) (lf 108862456250390) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837191354318991) (lf 963849490866135056) (lf 13556596758) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 8043681219631762702360) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 9371864822732938641460) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 1044926383820439590) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 50031738724379) (lf 1116987273641484332) (lf 909835981346619442) (lf 50031738724379)) (node (lf 8389107765) (lf 9297996768450533867548) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9298086866831360507980) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 141302814310504) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 1135039055815114819) (lf 303139) (lf 303139)) (node (lf 15369674957) (lf 8043681222930297585694) (lf 15369674957) (lf 15369674957)) (node (lf 1908841) (lf 1044923633363648520) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 9076707886164538376200) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033385995) (lf 3211639) (lf 9076491716680959082510) (lf 5033385995)) (node (lf 12684992677) (lf 7527028270378879615000) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 9371765739143089799212) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440148023) (lf 738678859909857306) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 97316511015049) (lf 711654507528044572) (lf 90170288537626) (lf 97316511015049)) (node (lf 65424633159703) (lf 8855401009271242670104) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 9371864823832450269238) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 2105394) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981871590655615122) (lf 1080962874132160564) (lf 16778215474) (lf 981871590655615122)) (node (lf 4228341807) (lf 6715371534432717832222) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 9371909873022863589454) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 5239505895649074839560) (lf 3277079) (lf 3277079))) (node (node (lf 125356406571173) (lf 9297843639466133225488) (lf 125356406571173) (lf 125356406571173)) (node (lf 127008023109831) (lf 9150666011339979096094) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789159081) (lf 738678858970333196) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227975) (lf 7453124193896525578252) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1161964990027087876) (lf 3359063) (lf 90169349013516) (lf 1161964990027087876)) (node (lf 1384489) (lf 7379517363785671557136) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 9371756729744811786280) (lf 119310502125705) (lf 119310502125705)) (node (lf 201219084517454) (lf 1157515273717448718) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 112161729937549) (lf 3441021) (lf 127552879132686) (lf 112161729937549)) (node (lf 3288703017) (lf 7895990173451506008088) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 7822320302841473335342) (lf 16174948559) (lf 16174948559)) (node (lf 9372058511608756486326) (lf 747687708901818404) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 116558702772370) (lf 900806791725080606) (lf 137449289236506) (lf 116558702772370)) (node (lf 12416639145) (lf 6346436651858344083484) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 9371864826031473524794) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 1157559257941311558) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 1080973869248479299) (lf 135253487173706) (lf 17044242358287)) (node (lf 516157) (lf 6715425577628246376478) (lf 516157) (lf 516157)) (node (lf 1810649) (lf 9150666044325327929434) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 6051225685288554807304) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338245) (lf 3162467) (lf 111060070252556) (lf 40133315338245)) (node (lf 101716168335497) (lf 6715317487938654404632) (lf 101716168335497) (lf 101716168335497)) (node (lf 13826097355) (lf 7822320299542938452008) (lf 13826097355) (lf 13826097355)) (node (lf 16846332147) (lf 1157559254183215118) (lf 16846332147) (lf 16846332147))) (node (node (lf 96216999387271) (lf 774698305241579536) (lf 91266713174038) (lf 96216999387271)) (node (lf 32439284441139) (lf 8043600154838469885976) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482325) (lf 9372026949020989390894) (lf 16443482325) (lf 16443482325)) (node (lf 9445854496202495295672) (lf 1125990077601628196) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107210760) (lf 819747495654899752) (lf 134151425392676) (lf 84628054252200188107210760)) (node (lf 16845873339) (lf 8043591149838238384156) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 8855365006862502707272) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 17248878696) (lf 3416479) (lf 3416479))) (node (node (lf 999903581619609754) (lf 1080980466318344259) (lf 137455463252086) (lf 999903581619609754)) (node (lf 1515697) (lf 7600896314765679738910) (lf 1515697) (lf 1515697)) (node (lf 1908965) (lf 1157503178686709768) (lf 1908965) (lf 1908965)) (node (lf 3506473) (lf 1098953083654127624) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 909805195020648462) (lf 110512261177481)) (node (lf 12483674284) (lf 7895918115857467949080) (lf 12483674284) (lf 12483674284)) (node (lf 990906280989769868) (lf 8855392010868080934952) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104664461525) (lf 1318934) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361898509) (lf 1080943082922860560) (lf 15570108438) (lf 44531361898509)) (node (lf 16443154597) (lf 9371846792941266337816) (lf 16443154597) (lf 16443154597)) (node (lf 135254830153943) (lf 9372026952319524274228) (lf 135254830153943) (lf 135254830153943)) (node (lf 2072701) (lf 1098969579348983846) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426501148682) (lf 819750793317302307) (lf 1098987168514752562) (lf 10404369013426501148682)) (node (lf 12685107381) (lf 9371846795140289593372) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 9371909871923351961676) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 1157560359734657128) (lf 3211535) (lf 3211535))) (node (node (lf 29139809902597) (lf 1144050653250650179) (lf 29139809902597) (lf 29139809902597)) (node (lf 15302557896) (lf 8043699237328807100446) (lf 15302557896) (lf 15302557896)) (node (lf 66527500509225) (lf 1098966828892192776) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 134149546344456) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42332338626565) (lf 3309943) (lf 891790796242960398) (lf 42332338626565)) (node (lf 1433647) (lf 8043537104443686584344) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 7822320301741961707564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1684415537855774774) (lf 141297579343898) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674566190327676371080) (lf 810733698323603484) (lf 91269800181786) (lf 7674566190327676371080)) (node (lf 104465954168998) (lf 9372062965723380514840) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711885015) (lf 9371873831031705026614) (lf 16711885015) (lf 16711885015)) (node (lf 8523833463) (lf 17247862834) (lf 8523833463) (lf 8523833463))) (node (node (lf 1286173) (lf 837769590745808950) (lf 111063962566726) (lf 1286173)) (node (lf 4228309023) (lf 7600815249972386922526) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 9298239990318203011150) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 8559919828922833928200) (lf 3408153) (lf 3408153))) (node (node (lf 1324083581899038754) (lf 6862891436130552741904) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 963883583378350214) (lf 7600833269868454576168) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8855486620552901755048) (lf 88520081686540) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424585) (lf 693631310174011404) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 2483101701) (lf 3359067) (lf 9224110704167666089996) (lf 2483101701)) (node (lf 57727649128487) (lf 8043618164838932889616) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143177) (lf 7896026211044618059816) (lf 15638143177) (lf 15638143177)) (node (lf 201219084238894) (lf 141296774037518) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 25839664226315) (lf 3359103) (lf 137448483930126) (lf 25839664226315)) (node (lf 7583703081) (lf 9297942723055982067736) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 9150485876150976970798) (lf 14027432081) (lf 14027432081)) (node (lf 66528306077753) (lf 891802896977936420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30238650343447) (lf 963857187447791646) (lf 7453232293481722200100) (lf 30238650343447)) (node (lf 12416622745) (lf 6862945485923151052828) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 8043735281518988918842) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 1157562556476244038) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 1080976068271767619) (lf 9076843030437243453514) (lf 52228882915343)) (node (lf 499761) (lf 7896017198347805163550) (lf 499761) (lf 499761)) (node (lf 1777873) (lf 9298276037806919712880) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 84671522357256) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 127552744914956) (lf 40133852274697)) (node (lf 128104984289445) (lf 7895909108658213191704) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162635) (lf 9150485872852442087464) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867093) (lf 88521021014038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198713999) (lf 819734300642795536) (lf 127550328553494) (lf 113811198713999)) (node (lf 1378133375436873762) (lf 9371765728147973521432) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 48934106488855) (lf 7379517383576880857140) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727731871803) (lf 891803996489564198) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14564139161) (lf 1116985074618007587) (lf 7453376409769309945894) (lf 14564139161)) (node (lf 1126004373065261210) (lf 8043600157037493141532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820701) (lf 8855401035659521736776) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 16375881844) (lf 3547567) (lf 3547567))) (node (node (lf 270367) (lf 1135024762163740739) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 8855274911780210950174) (lf 2105521) (lf 2105521)) (node (lf 1876133) (lf 738678858701897736) (lf 1876133) (lf 1876133)) (node (lf 3457325) (lf 8560181037701221892104) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900812294115631238) (lf 3342703) (lf 6051225688587089690638) (lf 900812294115631238)) (node (lf 1417261) (lf 9297870665461944008728) (lf 1417261) (lf 1417261)) (node (lf 5302214671) (lf 9371909852132142661672) (lf 5302214671) (lf 5302214671)) (node (lf 9298276040563618513076) (lf 10805411862) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82208726765350394861289480) (lf 1134986279256612880) (lf 16778215446) (lf 82208726765350394861289480)) (node (lf 31339772698647) (lf 7896134288639582126104) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 8043618185729653817398) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 1125991177113255974) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 102814874558611) (lf 1080959575597105187) (lf 111057922768946) (lf 102814874558611)) (node (lf 12685058221) (lf 9150566931048665137180) (lf 12685058221) (lf 12685058221)) (node (lf 8523604059) (lf 9298239989218691383372) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 141303619682412) (lf 3375377) (lf 3375377))) (node (node (lf 10773132750418740527108) (lf 6420151563962208682000) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468220762355195970) (lf 8043735266125826129950) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1621361843598065704) (lf 1125988426656464904) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408193) (lf 9224416946743304585224) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42333143932933) (lf 3424633) (lf 78072573739022) (lf 42333143932933)) (node (lf 4228243471) (lf 9371702677753190219800) (lf 4228243471) (lf 4228243471)) (node (lf 1712209) (lf 9372026947921477763116) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 10805788698) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269907) (lf 981870486713819164) (lf 1125984577425653786) (lf 1269907)) (node (lf 1107989974287311014) (lf 6641539521041959993372) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 9298122883533751631926) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889951) (lf 141303753916466) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10478164982626875817996) (lf 963870381587324982) (lf 127556637229126) (lf 10478164982626875817996)) (node (lf 8523341855) (lf 9150341752166807830558) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 9372081009808703979598) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 5682236760618164142088) (lf 3522841) (lf 3522841))) (node (node (lf 96218610196615) (lf 6862900443329807499280) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 7600842277067709333544) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 17248124940) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 1044912086343401484) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 13355786375) (lf 3318163) (lf 909804095509250060) (lf 13355786375)) (node (lf 89462576903014139050622984) (lf 9371864802941729341456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1663051) (lf 9371765736944066543656) (lf 1663051) (lf 1663051)) (node (lf 7584194609) (lf 1157536164438687758) (lf 7584194609) (lf 7584194609))) (node (node (lf 25840603750411) (lf 3506559) (lf 1125977980356362254) (lf 25840603750411)) (node (lf 11879702673) (lf 7600869289869380583448) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 9150512897748741242926) (lf 1744981) (lf 1744981)) (node (lf 136905775554793) (lf 17248321572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252030385236410391) (lf 1116979577059827742) (lf 11006263332) (lf 1252030385236410391)) (node (lf 16711622809) (lf 8043537106642709839900) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253801626) (lf 8855419042361449857082) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227907) (lf 17248632906) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431767) (lf 1144026463994478659) (lf 134155988795496) (lf 52231030431767)) (node (lf 1564857) (lf 7600878300367170224158) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 141300532297761) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 7305649318299359805448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300036) (lf 3228009) (lf 137448349712396) (lf 9740205152083120300036)) (node (lf 128105521160329) (lf 6420178589958019465240) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504204) (lf 9298077839840896450600) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1675407239156768852) (lf 91270269943830) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 113811198828687) (lf 918813493921603600) (lf 108858899480598) (lf 113811198828687)) (node (lf 64324987412517) (lf 8043618169236979400728) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856315822150) (lf 7822320306140008218676) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067032763) (lf 11140382753) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044376608779) (lf 783720897659125804) (lf 11140956198) (lf 17044376608779)) (node (lf 4094124061) (lf 7896044218846057807900) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 9372026963314640552008) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 17248993398) (lf 3227913) (lf 3227913))) (node (node (lf 1319071) (lf 1144034160575987779) (lf 1319071) (lf 1319071)) (node (lf 614467) (lf 7527172388865490616350) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 909815644542287880) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 111059801817096) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 84671925010446) (lf 1812045835)) (node (lf 11068532865973856010252) (lf 6641584554839210524696) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912858300559) (lf 9372026945722454507560) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040562678857908) (lf 135250735710230) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849055752) (lf 1116976278524944408) (lf 6125057707475405668378) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 9298086838244058185752) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 8043681236124437119030) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 111061479538738) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120407194820755) (lf 1135002771930857507) (lf 15570108466) (lf 120407194820755)) (node (lf 16980091053) (lf 9372080982320913285148) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 9372081008709192351820) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 1157560360539963508) (lf 3490065) (lf 3490065))) (node (node (lf 125906229502117) (lf 7895891089861657165840) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986823) (lf 8855419026968287068190) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 141296639590412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522881) (lf 9076897037348888281096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 8560181040999756775438) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 7895981166252251250712) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 7896026214343152943150) (lf 7583965261) (lf 7583965261)) (node (lf 140204310323415) (lf 1157552657918656538) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12147990675) (lf 756691601501478942) (lf 9002902905366661087258) (lf 12147990675)) (node (lf 3825655833) (lf 7526983236581629083676) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 9372026953419035902006) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 13288128545) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10537361549) (lf 1116992771199623222) (lf 137452242026566) (lf 10537361549)) (node (lf 17114325179) (lf 7895981169550786134046) (lf 17114325179) (lf 17114325179)) (node (lf 1056857) (lf 9372081013107238862932) (lf 1056857) (lf 1056857)) (node (lf 3293467) (lf 8559928836122088685576) (lf 3293467) (lf 3293467))) (node (node (lf 100617059360903) (lf 7895918111459421437968) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593321030) (lf 6715425583125804515368) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1639378441600868428) (lf 1098966829160628236) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3391821) (lf 6125012663782550487052) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 9076491715581447454732) (lf 548869)) (node (lf 1035923583082487942) (lf 8855193839290336739344) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012103) (lf 8043591156435308150824) (lf 15638012103) (lf 15638012103)) (node (lf 8523751471) (lf 141296773808142) (lf 8523751471) (lf 8523751471))) (node (node (lf 112711552966797) (lf 3375485) (lf 909805197302775822) (lf 112711552966797)) (node (lf 3288719405) (lf 7527055291976643887128) (lf 3288719405) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 9371783754641110941742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372063017957968232630) (lf 1107974029354909722) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14295670937) (lf 819741998096760862) (lf 10335649818) (lf 14295670937)) (node (lf 8120639529) (lf 9150296715071022415900) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844770185290) (lf 8043681238323460374586) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056893) (lf 1157552660871446598) (lf 1056893) (lf 1056893))) (node (node (lf 14832345229) (lf 1135009369000796218) (lf 127556905664586) (lf 14832345229)) (node (lf 17114325167) (lf 6862972508620426952734) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 9372026971011221946454) (lf 1827025) (lf 1827025)) (node (lf 3490077) (lf 9126985736) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8560181039900245147660) (lf 1122313)) (node (lf 92919941079177) (lf 5829873772398985314328) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175256455500754599946) (lf 8043618178033072422952) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011328954544) (lf 88520216379406) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 9961593105863934074890) (lf 711647908310794256) (lf 11006148630) (lf 9961593105863934074890)) (node (lf 11879653521) (lf 7600878297068635340824) (lf 11879653521) (lf 11879653521)) (node (lf 1531287651155116117) (lf 8855419035764380090414) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9445854497302812360888) (lf 1157559255659610148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759301641) (lf 774711499381112872) (lf 111061680865316) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 8043555121041219354652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 9372080998813587701818) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1107996569813041226) (lf 3318163) (lf 3318163))) (node (node (lf 122608365592719) (lf 1117005965339246659) (lf 16778215532) (lf 122608365592719)) (node (lf 1548465) (lf 9371765731446508404766) (lf 1548465) (lf 1548465)) (node (lf 1990887) (lf 725156514947497992) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 909801896485994504) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261111943) (lf 3260781) (lf 693632409685639182) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 7526983234382605828120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849485) (lf 9150512894450206359592) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028053) (lf 141300532297750) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354310790) (lf 963849490866397200) (lf 1044946171204288534) (lf 927837191354310790)) (node (lf 12416622757) (lf 8855337958876459368472) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068487) (lf 8855364995867386429492) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663316666) (lf 1157552658723962918) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738740763) (lf 1135001672419401772) (lf 13288128562) (lf 50031738740763)) (node (lf 4094009373) (lf 9371783744745506291740) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 8855392030659290234956) (lf 16980353237) (lf 16980353237)) (node (lf 3260685) (lf 1099005863232700520) (lf 3260685) (lf 3260685))) (node (node (lf 319523) (lf 1144046255204073507) (lf 319523) (lf 319523)) (node (lf 125358554317000) (lf 9150485867354883948574) (lf 125358554317000) (lf 125358554317000)) (node (lf 66528037642313) (lf 1157552656710696968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 9224281838754483224584) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3228023) (lf 6125057700878335901710) (lf 1155085)) (node (lf 11611185293) (lf 7600815246673852039192) (lf 11611185293) (lf 11611185293)) (node (lf 122609439662223) (lf 7379535393577343860780) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826975031351) (lf 1157515274522755098) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697059465) (lf 774704902311346204) (lf 8560027925209495666714) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 9150548914451132366872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 7896134305132256542774) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 127554154201138) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 981886983952629915) (lf 1116991671687872547) (lf 1099005860212703282) (lf 981886983952629915)) (node (lf 4228341791) (lf 6862945487022662680606) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 9298140911126400680014) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 7305541231908302716936) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 9371630615761105649680) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 9372026940224896368670) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835670185) (lf 738667313360044044) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260743) (lf 78074720927756) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 738667311950757900) (lf 1204359)) (node (lf 26940786663461) (lf 7896026197850478526480) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 7379517376979811090472) (lf 128106595147913) (lf 128106595147913)) (node (lf 201219084517422) (lf 747686058359308302) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 112161730035853) (lf 3473789) (lf 9530343438) (lf 112161730035853)) (node (lf 3288702993) (lf 8043564126041450856472) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 7896107279136445759534) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 90170758414372) (lf 2039929) (lf 2039929))) (node (node (lf 116560313385106) (lf 927828389891694622) (lf 9003056027753991962650) (lf 116560313385106)) (node (lf 12416639129) (lf 6420223628153316507676) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 8043708259921224646714) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 1107994370789785670) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870935) (lf 1117002666804314179) (lf 137452510462026) (lf 34636696870935)) (node (lf 516153) (lf 6862999530218191224862) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 9298239996915272777818) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 6125012661583527231496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666164741) (lf 3195235) (lf 8560199054298754662412) (lf 22541666164741)) (node (lf 128105521160359) (lf 6862891440528599253016) (lf 128105521160359) (lf 128105521160359)) (node (lf 14631403723) (lf 7896107275837910876200) (lf 14631403723) (lf 14631403723)) (node (lf 16846348531) (lf 1157560353694859278) (lf 16846348531) (lf 16846348531))) (node (node (lf 113809185431687) (lf 783705503086960656) (lf 1125991174495322134) (lf 113809185431687)) (node (lf 11289668611578937106466) (lf 8855256894083166552088) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1810645) (lf 9298276001523035996206) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 1157562554194542628) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774792) (lf 900812289283219496) (lf 135250937036836) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 6863008536317934354460) (lf 12819325083) (lf 12819325083)) (node (lf 6241869853) (lf 9150512912042392404040) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 1319020) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104910) (lf 1135023662652096579) (lf 9224480049914646020200) (lf 8191210140627843104910)) (node (lf 1515681) (lf 7822257243650597011486) (lf 1515681) (lf 1515681)) (node (lf 15638241445) (lf 88519813021704) (lf 15638241445) (lf 15638241445)) (node (lf 3522857) (lf 1125974681821003784) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261243017) (lf 3244399) (lf 9529638926) (lf 110512261243017)) (node (lf 1425580) (lf 8043492068447412797464) (lf 1425580) (lf 1425580)) (node (lf 1695823) (lf 8043744278822639026216) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 2105366) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175854089) (lf 1116971880478433296) (lf 884758) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 7600977376260437671960) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135254427492550) (lf 9372080995515052818484) (lf 135254427492550) (lf 135254427492550)) (node (lf 68727732084845) (lf 1157559255793827878) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87421711769747) (lf 918829986596020270) (lf 1126008766681628722) (lf 87421711769747)) (node (lf 12685107373) (lf 8043699236229295472668) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 8855419052257054507084) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 1126027460996972648) (lf 3244303) (lf 3244303))) (node (node (lf 10773132750418941878306) (lf 1144052852273938467) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15302557900) (lf 9298077834343338311710) (lf 15302557900) (lf 15302557900)) (node (lf 1621361844068098120) (lf 1157559253780561928) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506491) (lf 135249057988616) (lf 3506491) (lf 3506491)))) (node (node (node (lf 24740957921293) (lf 3342711) (lf 909805195020877838) (lf 24740957921293)) (node (lf 3288719399) (lf 8855193843688383250456) (lf 3288719399) (lf 3288719399)) (node (lf 999913480378728590) (lf 9371864818334892130348) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140204444672243) (lf 891801247240732698) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252850316) (lf 819740898585133084) (lf 891797393312727066) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 9372080980121890029592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384921) (lf 9371900852629469298742) (lf 14564384921) (lf 14564384921)) (node (lf 8523833439) (lf 134151224066098) (lf 8523833439) (lf 8523833439))) (node (node (lf 33537051025421) (lf 900819985864613942) (lf 8560199086184591867974) (lf 33537051025421)) (node (lf 8523341879) (lf 7822176178857304195102) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 9372026966613175435342) (lf 17114587343) (lf 17114587343)) (node (lf 3424537) (lf 630578721870413832) (lf 3424537) (lf 3424537))) (node (node (lf 1324087979945549858) (lf 8043483056850111528976) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1035941177416278150) (lf 6641611585233067819048) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9150634525732254580904) (lf 141296639819788) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457353) (lf 891789696731103244) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 2483134469) (lf 3440987) (lf 91268860657676) (lf 2483134469)) (node (lf 57727112241161) (lf 7600959357463881646096) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 8043600163634562908200) (lf 14564270217) (lf 14564270217)) (node (lf 1974385) (lf 891801246435426318) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 3383707) (lf 9076842997451894620174) (lf 25840603766799)) (node (lf 7583703057) (lf 9371729699350954491928) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 9298077843139431333934) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 909817295487451172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47830836387863) (lf 981871586225709086) (lf 91270471270436) (lf 47830836387863)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356763) (lf 8043744288718243676218) (lf 138003676356763) (lf 138003676356763)) (node (lf 3187075) (lf 13556596769) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431771) (lf 1135019264605519907) (lf 9224416983027188301898) (lf 52231030431771)) (node (lf 1056829) (lf 8043591150937750011934) (lf 1056829) (lf 1056829)) (node (lf 2105561) (lf 9372063014101892137072) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 8559982879317617229832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 9396125708) (lf 40134926016521)) (node (lf 101716168319113) (lf 8043483061248158040088) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 9298059825442386935848) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 141297579147286) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938911367) (lf 819734301515366416) (lf 909835981346619414) (lf 96217938911367)) (node (lf 1482805) (lf 7379535382582227583000) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 7896026217641687826484) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243499579) (lf 1157533967026012198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119309428007049) (lf 1116985074618228776) (lf 108862791794726) (lf 119309428007049)) (node (lf 1548349) (lf 9371765730346996776988) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9150548940839411433544) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 16375619700) (lf 3383707) (lf 3383707))) (node (node (lf 270365) (lf 1080983764853276707) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 9150422816960100646942) (lf 2105505) (lf 2105505)) (node (lf 16577798375) (lf 747686057956655112) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 891787500258377736) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294652502150) (lf 3408241) (lf 6125012664882062114830) (lf 900812294652502150)) (node (lf 59927477723173) (lf 9371657641756916432920) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302181903) (lf 8855419032465845207080) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040563618382004) (lf 17247862806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907356971112272592904) (lf 1143993478645571600) (lf 1099005860212703254) (lf 82209907356971112272592904)) (node (lf 34638307680295) (lf 8043708241229526974488) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 9297996782744185028662) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 1157562554328760358) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407060603027) (lf 1080959575597277230) (lf 1098989367538040882) (lf 120407060603027)) (node (lf 12685058205) (lf 9298140883638609985564) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 9372026965513663807564) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 135250735710316) (lf 3408145) (lf 3408145))) (node (node (lf 99517413531813) (lf 6715299469142098378768) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849154) (lf 8043744273325080887326) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 132506789404873) (lf 725157614727577612) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440961) (lf 1098953083654602760) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 1107963581577969678) (lf 42334217805837)) (node (lf 11879702695) (lf 6420241640352802766872) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 9372080991117006307372) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 10335821850) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10537345171) (lf 1080949679992627228) (lf 108861986488346) (lf 10537345171)) (node (lf 135252682399910) (lf 6715326497336932417564) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711885001) (lf 9371909859828724056118) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889919) (lf 141304022384690) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10478164998020239958042) (lf 1080963973643681827) (lf 13288439878) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 9297915704756752678942) (lf 12819325111) (lf 12819325111)) (node (lf 761945) (lf 8855419056655101018196) (lf 761945) (lf 761945)) (node (lf 3195163) (lf 7305550239107557474312) (lf 3195163) (lf 3195163))) (node (node (lf 127005338443943) (lf 7379409277394614468624) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 7895990182247599030312) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930605) (lf 1044923633632083980) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260747) (lf 1107962482066112524) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 11208351879) (lf 3375457) (lf 9395650572) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 7896134284241535614992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 7379535391378320605224) (lf 50033081294923) (lf 50033081294923)) (node (lf 111225898279994892218925104) (lf 10805690382) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 43433863536651) (lf 3539327) (lf 10334978070) (lf 43433863536651)) (node (lf 16174686383) (lf 7896017195049270280216) (lf 16174686383) (lf 16174686383)) (node (lf 1531287651155116117) (lf 9298086850338686091310) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136905775554745) (lf 1044925284308811812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1252047977422454807) (lf 1116979577060089886) (lf 90167201644580) (lf 1252047977422454807)) (node (lf 1531963) (lf 8855193845887406506012) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051418) (lf 9150566947541339553850) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3252619) (lf 1044946175029739594) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798350) (lf 954876376337989699) (lf 135255500439656) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 7896026205547059920926) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 2105377) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 90169080578056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 84122371432583) (lf 3309929) (lf 9003056020057410568204) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 6641539518842936737816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432139) (lf 9371864816135868874792) (lf 14027432139) (lf 14027432139)) (node (lf 1675405039931916340) (lf 141298384551958) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 783713206245908614) (lf 927820693310300176) (lf 1098987168514752534) (lf 783713206245908614)) (node (lf 11363464596172608782372) (lf 7600959361861928157208) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12618104422856315822102) (lf 7896107282434980642868) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140204578660539) (lf 11141390374) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 32437673631771) (lf 900814488306475052) (lf 134151559610406) (lf 32437673631771)) (node (lf 8389107771) (lf 8043618171436002656284) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 9298276015816687157320) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 16778535034) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 1117024657037197347) (lf 1319069) (lf 1319069)) (node (lf 14295867593) (lf 7600959365160463040542) (lf 14295867593) (lf 14295867593)) (node (lf 16577781927) (lf 1157536164036034568) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 8560199052099731406856) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033271307) (lf 3178869) (lf 8559982882616152113166) (lf 5033271307)) (node (lf 90673421238059478307602444) (lf 6715371531134182948888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 9298275998224501112872) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 141303753916438) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 1116976278525206552) (lf 738675004639838234) (lf 79724190736521)) (node (lf 65424633258007) (lf 9371873814539030609944) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 8855337975369133785142) (lf 8120901717) (lf 8120901717)) (node (lf 139105067049149) (lf 409633) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 120409073901723) (lf 1135002771931029550) (lf 884786) (lf 120409073901723)) (node (lf 16980091037) (lf 6346436652957855711262) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 8855401038958056620110) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 1157562559563251828) (lf 3522833) (lf 3522833))) (node (node (lf 98967590600869) (lf 8043465042451602014224) (lf 98967590600869) (lf 98967590600869)) (node (lf 127008023060679) (lf 9150566932148176764958) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 725164211797442572) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 9224479997138087886856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 891790798793261070) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 6641611576436974796824) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 9150404811357684154414) (lf 5436448785) (lf 5436448785)) (node (lf 140204310323383) (lf 88521021685786) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14295474323) (lf 756691603313459230) (lf 9224263834251578359834) (lf 14295474323)) (node (lf 8120639543) (lf 7822131141761518780444) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 9372062982216054931510) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153061709118423230) (lf 13288874054) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12684861595) (lf 1135007169977540662) (lf 9003056051943247773766) (lf 12684861595)) (node (lf 12819292335) (lf 8043555122140730982430) (lf 12819292335) (lf 12819292335)) (node (lf 729121) (lf 9298140915524447191126) (lf 729121) (lf 729121)) (node (lf 3375389) (lf 639585921125171208) (lf 3375389) (lf 3375389))) (node (node (lf 127005875364007) (lf 8043492064049366286352) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 7379508369780556333096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639378441600868396) (lf 1157559254048997388) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3457357) (lf 693631311784656908) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286731) (lf 3424597) (lf 6125057699778824273932) (lf 286731)) (node (lf 1035927981128999046) (lf 6715398548333900709904) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512009) (lf 8855247895680004816936) (lf 13490512009) (lf 13490512009)) (node (lf 7583948847) (lf 725164211931660302) (lf 7583948847) (lf 7583948847))) (node (node (lf 94568470151309) (lf 3391869) (lf 9002920913168100835342) (lf 94568470151309)) (node (lf 3288719377) (lf 7600842268271616311320) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 7527172397661583638574) (lf 14027448525) (lf 14027448525)) (node (lf 9150697582724241866934) (lf 1157560354500165658) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295670941) (lf 837756396606275614) (lf 134150754304026) (lf 14295670941)) (node (lf 8120639513) (lf 9297870667660967264284) (lf 8120639513) (lf 8120639513)) (node (lf 12765570287955624935450) (lf 9150485882748046737466) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1056889) (lf 108862456561734) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939724) (lf 954873077803057219) (lf 13556875338) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 7379481342685233922078) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 9372062999808240975958) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 1044909887320145928) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 891789699281633292) (lf 13745036271621)) (node (lf 128104447402149) (lf 6198808653873847435288) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 7527172394363048755240) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011328954544) (lf 141296774512654) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 9961593105864873598986) (lf 711647910458277904) (lf 11140382742) (lf 9961593105864873598986)) (node (lf 16174686377) (lf 7822239225953552613400) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 9150666020136072118318) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302812229816) (lf 1107975679092113444) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945346057) (lf 783718697226534947) (lf 127554355527716) (lf 48929945346057)) (node (lf 11585104751533025091610) (lf 9371720694350722990108) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869909) (lf 9298077857433082495048) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 1157562556744679498) (lf 3326211) (lf 3326211))) (node (node (lf 855771900802187406) (lf 1135020364117164099) (lf 135256305746036) (lf 855771900802187406)) (node (lf 1548449) (lf 7379535385880762466334) (lf 1548449) (lf 1548449)) (node (lf 16242229476) (lf 1157502079175065608) (lf 16242229476) (lf 16242229476)) (node (lf 3424553) (lf 9127215112) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92919001391241) (lf 3309933) (lf 78068681195534) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 7600770210677578252312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432077) (lf 9371873823335123632168) (lf 14027432077) (lf 14027432077)) (node (lf 139104933028021) (lf 111061479538710) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 981863889644314640) (lf 1098989367538040854) (lf 1187857)) (node (lf 16443187381) (lf 9150485864056349065240) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568621101254) (lf 9150666023434607001652) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1135045111048782010) (lf 91270270517286) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10404224882845128286218) (lf 1144008871808360492) (lf 1044943972181000242) (lf 10404224882845128286218)) (node (lf 8389107757) (lf 8043681221830785957916) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 9371900864724097204300) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 1157559260223012968) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 1144046255204073539) (lf 417827) (lf 417827)) (node (lf 14228750536) (lf 9298059819944828796958) (lf 14228750536) (lf 14228750536)) (node (lf 66528037642281) (lf 88519813726216) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 127552476479496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 15944059559947) (lf 3252619) (lf 90169483231246) (lf 15944059559947)) (node (lf 12684992653) (lf 7822176175558769311768) (lf 12684992653) (lf 12684992653)) (node (lf 999913480378728646) (lf 8043618180232095678508) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1684415537923154006) (lf 747686059164614682) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 114908697043081) (lf 783712100156727324) (lf 9076536759274302636058) (lf 114908697043081)) (node (lf 135802102669479) (lf 9371909843336049639448) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 8855364996966898057270) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609204125884) (lf 141302814277682) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 981886983818403986) (lf 1116991671687995444) (lf 1126027458379579442) (lf 981886983818403986)) (node (lf 8523341883) (lf 7379454321087469649950) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 9371927887421373104206) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 7453115184498247565320) (lf 3326231) (lf 3326231))) (node (node (lf 10846928735012546469922) (lf 5829873768000938803216) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127007486173319) (lf 9372080983420424912926) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052579048063176) (lf 1157515273583230988) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293511) (lf 8559928838321111941132) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1196166) (lf 3490135) (lf 9002749775282748817420) (lf 1196166)) (node (lf 22542605918217) (lf 9150404794865009737744) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 7600878305864728363048) (lf 15638077641) (lf 15638077641)) (node (lf 201218144714798) (lf 1157516373229092878) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 918828892453732493) (lf 3506557) (lf 134149948997646) (lf 918828892453732493)) (node (lf 7583703085) (lf 8855220865286147522584) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 8043681231726390607918) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393833) (lf 90168610930724) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 116560313417874) (lf 954849988058832926) (lf 9076843004048964386842) (lf 116560313417874)) (node (lf 16711622839) (lf 6641584557038233780252) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 9298086856935755857978) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 1157560357452955718) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915351) (lf 1135017065582231619) (lf 1044946171472969802) (lf 52228882915351)) (node (lf 516145) (lf 7379508364282998194206) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 9372026973210245202010) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 693629112761401352) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209157) (lf 3228003) (lf 909804097791148044) (lf 40133852209157)) (node (lf 128104447402121) (lf 7379400274593406222360) (lf 128104447402121) (lf 128104447402121)) (node (lf 14631420107) (lf 8043681228427855724584) (lf 14631420107) (lf 14631420107)) (node (lf 137455464251635) (lf 1125988427059118094) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 96217938927759) (lf 783705504496336912) (lf 111055640870934) (lf 96217938927759)) (node (lf 1378131176279400482) (lf 9150404799263056248856) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 2007253) (lf 9372062977818008420398) (lf 2007253) (lf 2007253)) (node (lf 69827377979483) (lf 91270270042150) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12416393353) (lf 963862685005930536) (lf 137449960325156) (lf 12416393353)) (node (lf 16845889723) (lf 7379517370382741323804) (lf 16845889723) (lf 16845889723)) (node (lf 6241820749) (lf 9150539933640156676168) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 2105452) (lf 3482023) (lf 3482023))) (node (node (lf 999903581619609742) (lf 981902372551442499) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105529) (lf 7896044219945569435678) (lf 2105529) (lf 2105529)) (node (lf 2007269) (lf 141296371154952) (lf 2007269) (lf 2007269)) (node (lf 3391789) (lf 7453376393276635529224) (lf 3391789) (lf 3391789)))) (node (node (node (lf 756688309946753158) (lf 3285391) (lf 1044913185855029262) (lf 756688309946753158)) (node (lf 1523884) (lf 8855148807692109463576) (lf 1523884) (lf 1523884)) (node (lf 5302214727) (lf 8855401018067335692328) (lf 5302214727) (lf 5302214727)) (node (lf 139104664330421) (lf 127554154201110) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898505) (lf 1116971880478695440) (lf 16375513110) (lf 44531361898505)) (node (lf 1499191) (lf 9371864807339775852568) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101254) (lf 7379535399074901999670) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727329366109) (lf 1107976778603741222) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 102815008792731) (lf 927837185984806947) (lf 13556596786) (lf 102815008792731)) (node (lf 12685107357) (lf 9371864809538799108124) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 9150566957436944203852) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1157562558757945448) (lf 3293455) (lf 3293455))) (node (node (lf 10773096719422698307588) (lf 1144052852273938499) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 9371864810638310735902) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098088) (lf 1107974028146950152) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3350935) (lf 137448081276936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3375481) (lf 9529868302) (lf 42333143965709)) (node (lf 4228243495) (lf 9150341748868272947224) (lf 4228243495) (lf 4228243495)) (node (lf 999913480378695822) (lf 7896134299634698403884) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905775538391) (lf 909815645750247450) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7674638256168252850312) (lf 918820090991370268) (lf 10335174682) (lf 7674638256168252850312)) (node (lf 135252682408119) (lf 6198817663272125448220) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368585) (lf 8855401025763917086774) (lf 14564368585) (lf 14564368585)) (node (lf 8523800671) (lf 141303619682354) (lf 8523800671) (lf 8523800671))) (node (node (lf 51129237069837) (lf 927841584031490102) (lf 9002920943954426413126) (lf 51129237069837)) (node (lf 4228243487) (lf 7895963155152276619294) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 9298276019115222040654) (lf 14966972575) (lf 14966972575)) (node (lf 3473689) (lf 9002641686692668473352) (lf 3473689) (lf 3473689))) (node (node (lf 1324087980348203042) (lf 6641539514444890226704) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1035945575462789254) (lf 6715398561528040243240) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052579047833768) (lf 909815644810723340) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539273) (lf 909804095509020684) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 9597689991) (lf 3490139) (lf 9224119711366920847372) (lf 9597689991)) (node (lf 26940786647049) (lf 7896107262643771342864) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 8855256902879259574312) (lf 15638012041) (lf 15638012041)) (node (lf 7584194665) (lf 1157533965415399438) (lf 7584194665) (lf 7584194665))) (node (node (lf 43432789811215) (lf 3441023) (lf 9224416950041839468558) (lf 43432789811215)) (node (lf 11879702701) (lf 6715425574329711493144) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 9371864819434403758126) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445145505848) (lf 1157536165915082788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447000599) (lf 1080950779503992862) (lf 9076545771971115532324) (lf 47832447000599)) (node (lf 12416524441) (lf 7600815248872875294748) (lf 12416524441) (lf 12416524441)) (node (lf 138003407790235) (lf 9298122885732774887482) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195139) (lf 13557309514) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 1135019264605519939) (lf 9224480033421971603530) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 6863008537417445982238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 9372081028500401651824) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 9002704737087451774984) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 134149814779916) (lf 40134926082057)) (node (lf 128105521160357) (lf 6198817661073102192664) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625468941) (lf 9371846801737359360040) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528305913909) (lf 90170758299670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124955783) (lf 900799095143424016) (lf 13288128534) (lf 113810124955783)) (node (lf 31339638579237) (lf 7600896311467144855576) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907479) (lf 9371765743541136310324) (lf 65427317907479) (lf 65427317907479)) (node (lf 1702428837122097210) (lf 909818394999078950) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 972878685320454280) (lf 1134999473396146216) (lf 111061815083046) (lf 972878685320454280)) (node (lf 4094124085) (lf 7379535384781250838556) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 9371909869724328706120) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 17248977012) (lf 3178761) (lf 3178761))) (node (node (lf 270361) (lf 1080983764853276739) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 9297996769550045495326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638257863) (lf 1157516372826439688) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 9002902895471056437256) (lf 3162419) (lf 3162419)))) (node (node (node (lf 900812294652559497) (lf 3441009) (lf 693632411296284686) (lf 900812294652559497)) (node (lf 59926403915789) (lf 6346436649659320827928) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 9150666016837537234984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150688575524852891828) (lf 134151224066070) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82209907429036952849072140) (lf 783709901133471768) (lf 1108013059601661974) (lf 82209907429036952849072140)) (node (lf 34638307680279) (lf 8855364980474223640600) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401673) (lf 7822320307239519846454) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 108862456250418) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073885339) (lf 1116988373152940067) (lf 1107996566926999602) (lf 120409073885339)) (node (lf 16980091061) (lf 9371927859933582409756) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 9298276018015710412876) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 141303753916524) (lf 3440913) (lf 3440913))) (node (node (lf 125905692598437) (lf 7379382255796850196496) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 8855401012569777553438) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 1157503178955145228) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473729) (lf 1107960283043561480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 7453376396575170412558) (lf 80999653353768227677749252)) (node (lf 11879702671) (lf 7379472332187444281368) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 7379508373079091216430) (lf 5436465169) (lf 5436465169)) (node (lf 140204310421719) (lf 17248239642) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147957907) (lf 1116978477548462108) (lf 8560181047596826542106) (lf 12147957907)) (node (lf 1515577) (lf 6862900449926877265948) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 9298140897932261146678) (lf 14564270233) (lf 14564270233)) (node (lf 140204578693311) (lf 909835987185123398) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 85837127663781805736280076) (lf 1080963973643788342) (lf 134153707094086) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 6862963501421172195358) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 9298239993616737894484) (lf 761937) (lf 761937)) (node (lf 3244315) (lf 7453124191697502322696) (lf 3244315) (lf 3244315))) (node (node (lf 100616656707719) (lf 7526983229984559317008) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 8855220874082240544808) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722466349) (lf 1157552656979132428) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293515) (lf 1125976880844029964) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13355835527) (lf 3408225) (lf 1125976880844259340) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 9372026932528314974224) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12175256455500821782594) (lf 7600896320263237877800) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 140753663492304) (lf 17248141326) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 43433863667727) (lf 684626312694005776) (lf 1044919782924828694) (lf 43433863667727)) (node (lf 11879686313) (lf 6863008534118911098904) (lf 11879686313) (lf 11879686313)) (node (lf 186923151458389) (lf 8855401021365870575662) (lf 186923151458389) (lf 186923151458389)) (node (lf 136905775456473) (lf 1157552658589745188) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1252047979033067543) (lf 1134993975837745182) (lf 7453376408669798318116) (lf 1252047979033067543)) (node (lf 33539064487963) (lf 9150341751067296202780) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029609626) (lf 9298140900131284402234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 1157552661139882058) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550765582) (lf 963883575726948419) (lf 137454523727976) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 8043600158137004769310) (lf 1564833) (lf 1564833)) (node (lf 23757078562) (lf 141302814277665) (lf 23757078562) (lf 23757078562)) (node (lf 3227943) (lf 91268592222216) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 9224416948942327840780) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 6715326495137909162008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 7822347321140702724136) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675407238955171892) (lf 10804936726) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927828394321764486) (lf 927820693310562320) (lf 1107994367903711254) (lf 927828394321764486)) (node (lf 93091568025198314593337380) (lf 7822320290746845429784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 8043681235024925491252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138005018534075) (lf 11141128230) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 50029859676187) (lf 918828887084392492) (lf 135251071254566) (lf 50029859676187)) (node (lf 4094074925) (lf 8855274910680699322396) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 9372062992111659581512) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 17249026170) (lf 3178765) (lf 3178765))) (node (node (lf 1319065) (lf 1117024657037197379) (lf 1319065) (lf 1319065)) (node (lf 15369609417) (lf 7822320294045380313118) (lf 15369609417) (lf 15369609417)) (node (lf 15503777959) (lf 10805641224) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 909801898767892488) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1812062219) (lf 3277173) (lf 693632415188598798) (lf 1812062219)) (node (lf 11879686309) (lf 6862945483724127797272) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 9372062974519473537064) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 137449758998550) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316511015053) (lf 1134990677303123992) (lf 7305649328194964455450) (lf 97316511015053)) (node (lf 34638307581975) (lf 7896161310237346398232) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 9150485880549023481910) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975708) (lf 1318962) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120409073868947) (lf 1144009971319816227) (lf 16375513138) (lf 120409073868947)) (node (lf 1564735) (lf 6420223629252828135454) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 9150548944137946316878) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 1126035157578367094) (lf 3211543) (lf 3211543))) (node (node (lf 125355869667493) (lf 8855121781696298680336) (lf 125355869667493) (lf 125355869667493)) (node (lf 118210990497927) (lf 9298140884738121613342) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 693631317086257164) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 5682236762817187397644) (lf 3162439) (lf 3162439)))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 9002902898769591320590) (lf 95118293082253)) (node (lf 12819226767) (lf 6715398552731947221016) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 9371765740242601426990) (lf 7583965257) (lf 7583965257)) (node (lf 135805189939383) (lf 141297579819034) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295670931) (lf 783713199668355102) (lf 111061009776666) (lf 14295670931)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 51133398212635) (lf 9372080996614564446262) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153061708849987774) (lf 13288611910) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14832345243) (lf 1144014369366392867) (lf 1098987168515063878) (lf 14832345243)) (node (lf 12819292319) (lf 9371720695450234617886) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 9371927891819419615318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 9002650693891923230728) (lf 3391773) (lf 3391773))) (node (node (lf 127005338427527) (lf 6641584550441164013584) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098593320968) (lf 7600869298665473605672) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1639371844329504812) (lf 1107974028415385612) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3490125) (lf 7305604284502109274124) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p38163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2449348eab073a496c51b8265047a091c13d85b904124a161ba8250a4b7492494280f709ee0d045c74eab82d604e4130826704ca496c11e82470b724a1c52185dd1d56169c315927b077a0442755ceab1d5a0eda943c1bf249216541db5285a49203dc07c84f709f22e3c5df8bc5060214cc31b928182f20b0c3c088750f8949f60b5818b027200ac0138029019a031c0488011004a022493e839b24ce4a0493b52838c5a169a940c16b06260c5c5b383bd021d49f60b580c7010e09941338261011204e40dc809124d24a0c1af83a124fa28dc521800f047a091c2ee85e503ee07e45288a3f05fa491c9408a52a4fb05ac043826504c2492493e84f309ee043c5b3927b001e08f412385a903f2169a941c16b24b608f412385b924da290c00785dd0bca07dc0f98a51147e494c17e8369248e294c38692818a924974372927f8c56169a934c139012206ec0d3813924ca050c934527d8b46492427984f7079549ee0ea927986a60b3293bca3724eb0c44084527386760bdc1898317061a2d845b1927185560d842bc82bca4df16e42d3526d837e49242ca84f309ee043c5b3926b86a60a7c1db5269873e02440d483830b0615942b79249151a026456a52678376069a932c39f012206a41bc83830b0615bc9249263956e0264540526196ca0c5c520525f8f0a0e5c39887d8a4bb15243734c3594e2492c61a525ba4b2069c1db8a370b2a492292cc1bb037e28da92bc2c50446078292ac109249a043a929cb87249628ea928c5bf0411493e1df85a6a49b13cc924524b837e13dc09b5249837e04da3a5c74b10fe1fc23b1c023001d079e0c58027005200440f3901d00061d8a923c3492469491605392438f3e4906433874ca47b22543e452398b760fc291ac7050a720e5c0bc87d3223b22243bf41e784e2079a3b1c2d90ec53a3e38287090bf92106002800102961de439087f508491d8e08d87630e421e840f6471590ce22020f3c18b247205ac0138029018e004c0f382d91d1e48d41a48715010e099488e47158052000c0f580c70f361c54420923d011148fe20283e8a47b10c43004e8f9d1e48ee1328086a46b00a4013818b03ce0b6491c816b019a06e40088003246a1f4c395877f02f214b429b853903d6031c00280010f361e7438a871910821fc4300922b0846454a91cc16b018e48de1298086a46b0b4c16f8396a46716c42d352318afe12ec40e922f912a202a916c87d108148ae2218088a4531c5442085faa44f0b2c0f15225a40207aa911c82d0b3d15e63e187c50e561cb43e98781072e15e40bc41e78006079c08d92218f42487e4278762992f1c44386870b196232ac2f98c96a43b16641da83b3010603b290dd20907a1486640d87e6a3bf477c212471b8e36002a90bc017017d48563c7879aa37b1c4438791bca427002c391c7250e451ca639487a4a4231e941ea920f8e521fa2906c87f0e95482e1dc845123a947de0e291f703dd48263f3881b0f4533e6388870f0b92172c67c51bd8b92172c6c047f390ce1fca4b9c70d0e1625cc36286c10c5a46f2389c7130015481613281e2a37b0c741d081e5075e0bb40e287110e163b8c79d82db237947b60e291eca3ff06ac5d247998e521e628e4c443079925ce4b98ee29303002c8e481d292f7082c0ef49738b1e161c28d870d0e1626042d286c3063a25ec79b92030b421694386870f0ca60ad432881e5038a1c442ca8587075e0e8415687b90e321e743f08863240a0bb479d91ff12e612c42638f2b0cd619a41f183dd240e07a42e385cb19b9481e304860519cd48162d085a50e1a1c3c32981c50b6a3cac0f6821105963a6a8ffd1fd1c3e07941d783a105da25cc2e0801f08c210ac1de83eaa3fb07148fe497b863a25ec2dd8f01077247fc901c2d91c9925ee0f281c50e1e0ebc1d082ed1e760b6c15987b90f7a1c64390879d0fc220c44b98f2b0d1e25ec2cf49738b420714388870f0e1616542c385b7098e3c044b981ed03de082c2f883f307a2181c3048cfa9303163c2c3851b03ca16541d783a1130218ac31686bf05da3cec79b82db240a131c4b982db240548160f283a107664814230828304a1481679d82db03ca0e841d782ed240a16542c384cb07d148160f2870f07660ebc20384051b823cac122868f042a3062901c1c50b3e20b438c82510f3a09ac0f752018b3e1e7443f882c93031c3438586c3063a26028fec27103dd26060f2870f0e1616542c383af07420bac34191fd099647fc4b9c70f0e1625ec4c089730cbe3cea8ffc1c523c546f68fc82b312ee26043dc8605237947f616d91eea3f721fc3dc51f9838a0b6c8f1c59f23c60aca8fbc79d0e321ee415951f5838a0ab40f791f3a36e1ee28f8c2af0f721c643ce81eca3df0b6472e51ed85b60aca8f5c8310b3d47a63db878f90fa1e3a8f3d1e523c6167a8f2c2bb05611cfe43e873ea3a70eec8e951e39062478642787bca3bf002c3f991dd90ce1c6a8edc0dd002e03028ecc665195d475e3318d70a3ab473c21247f790361fda8e9d1cf0845474600f800ea39f47043f951cda3861fc28e5c3bb0b3d47263c7887d0e25471e00b800ea38b20b48e1c87f0fc1470638e91bf905e167a8dec7190f3a07ba8ddc4c90d0146e6433882ea36f21fc3ce51b5838a07ba8d9c1c7055946c60e382aea35f0ecc1d781f1047d) (ReplayFast.packedGroup 6 0xedc14f82a7053228e45279253067e1c2404c8a47256a4abc0c385250a8e152c2a68a49148a294c31c85f904ba1b643d9885b11194abe0de8185255d4ad62b6860514a94ace3e892b1912a224a957c489147a167426984e909ea13bc5258a5114920c0431b84b70116149c52684270a354ab600980010e021c2c386870f14aa294c52883430c6a0c0416187c30e561f4c1cb836706da051c08d92ab8eea4aa643f875ea54f1c04385870d0e1e29545298a5106e24a861a1830124cb18d493441a7804a004c00881b9019e03340148027005604e40c581e716f202440dd81a703520de41bf8383070e49941af83990b0215bc514818724e64a3c3818eab14624a8c9508a5901322992951ca8301322af2950c107073a009494e82470bba0f34042824aa53f19843328ae4a53b07541254eab866e0be415583971d560af2947ca9501322b72939ca7f01322a925e3c00f0ec62eee122802108311d8e11384050ec528c653e8099153528a6514809914612de604881bf2492134c2c1858b0b2a13cc27b84f909da06a45b38bc1177e2f1457c870702022e3c31b83010af212dc297853117762f1c1ae83b7030e0d7c0428b79067e49a616183971d571f0c44487d2896f1c1c25288050e56207c438857f096e1a522bcc29f16f20cfc16187c50e5a1ec412c41e7831604e40138029019a06e40488011002615e435681e705ee0e6c1d192671d5628dc188830b147a28fc938833324c140261248a389d570e8c1cd831724e60ccc5b24de584922d720f3c57903ce062c01580270052033406781b9018e0044009802524d23aac51b90091bc949f627a86a89bcb290c35680110026009493e8399073a4a849478de5048e4a742e185e51492294495492958c620b32947d2a107420e741cc86ad02d6075451c92a3253d4a2e1ba837724a30084928527d8022004c93e8de7251549f6008801324fa4a3c805477790ce1dda947c263251149f60b5928f25154026012802724d2062c01580130022031c0dc80cf005215e47558a43146e49f41d0839d073205ac8049295048e170c2f185e5149e294438492a701fe292495480870c6249ea954c4dd0a66129440288070e561cb443887810d320e440bc52a78d5a05ac94fc10b253b0e841ce8399095a12bc94e86e30692294a93ec025004e49a40158a43005228dc0b580c724fa4a540b5929f06a6021a94fc6ad02d64a7c14f8086a53f04e412385dd254e47241e6844906664a7a953c16b24b54a7e2908a410286293294ac16b247549f6013802b148649de063926d8222496e1de80889d5705ac924925b09e613dc936810f16ce0e747558b75201b091c803c5ab07952dd60ea80868af3079c0c581390056009c01480cd019e06e40488011002615e4806839b07460eac1d7926716ea401c51b8a430622402651e8341253d401e0068313062e0c349398b6516c64a540ee9007201249f41034b7582d649dc1d783a302d60c4c18b830d063649cc5b28b7316c62d84087929503ba12b4257900f0c6a1b9c5ba5295a026401c1249009040649f616e85bd2021404e2d981e0a01b15e40f3816b031600ac0138029019a033c0dc801100260094934927d07320e741d0929524b628dc521901314724034951c34501fe292429981790f021e0c396872f100e1ecc12e92a3048e0b342f2863114a24a9626e84a4a547076416592a5044e0f34247925d0c4e4a8a952c245079a178c92e92a3949e17d45295013a54a075480992a3200d4a960c5925b2542290a951c32f04f60942950ca3d06820e841ce8399253f05ac088929d895a0ef42578a450a6e05e43c1872f0ffa10ec3738a530be64a6e5278495252f178c3135295804a004c00881b9019a00a4013802b03ce15e4934927d07420e640c58eab14864a540b5810902164a5c94cc4af05994a5e51c82cb068a12b41de8a450a6e05e43c1872f0f6609742fc86e714a54a56013802524d2062c0148013002206e40158579019a079c93e8eab146e05ac94a810b095e49ea94ac025004e49a40c58013002206e4014802b0af203340f3927d1d5605ac0844eab82d6492426984f309ee043c5b38bbf0a664a545bc83451d554a561ce8399251b0754134527d831649f492d8a37251a4a2e9458a38a5271e0c39787b304b1403651c9289048e04441de85e320194a2e1a28a4304b21ecc397878302f214cc29b928b14914a3692d8a4302d6379c51e8341251a4a3c1ad8a530e0a14e40bc87850e62223c36a86310c7218d45248a5109de4a462f286aaa51f379c9468a3d053e0edc2c885971bd2378c1138111095e1b9c6fd86ab14a618d4528528d947a1c343878a5314a2044431a84af1bf949f60b5926d146e49f451c8345148605ac08582590f661cbc3c181790a6e4a2e1de8a44a01b291452785f720194a262d981e2a4fb04246f3c29f06a607546f38de3076d49b60b5924924da134c27984f716f22efc1a285331d5705e43c0872d100e127a2bcc16b031604e40158027005203340dc80c701220044009802524fa021c0448eab05ee0e6c1d183af24ce4a2451b8311061628f451f834124e249841248a3b06d2491c2bc8a53058618c492e5271868249c2944c2f706260c5c186831b24e62d945b98b6316c209241a08b5f06d203e42bc8b6d0c6e0b0a755c0c702d60224043800d0372)) (q (ReplayFast.packedGroup 6 0x3cc1c88003029e040c3af8b0b201e30546098b2318212c2e6118c25164630823afcc0518022c8c601400380520e44001816687231c0c3838c5e80070c740d380270052033406781b90022004c1c88b0b000605c458c8b0f16222c7c26c83950c6a18c459083310dc5000e00980030efe1e04395872d0fa61f141cb8b4b057a0b5c08d82b323f61d7a5a5cc0b06da2fea585cb4b161e0cfc1248b0a96d31cb44394b4b868230146048c030a5a1364597c173161b15fc3bf8889103d0e460dc8391161a0d040b8877f0f021cac39687d30f8a0e5c15e82d718360dc45f74b0d962e0264586439197da02645ff41e783764924269858309e613dc27c84ed035206bc079835f06f20dfc1c3839102a204045978b4903ce1c0c3838d3e83cf2d2c29381e7197a3aac66c4b4b997e3aac66d4b499a5e32ec66b87071d552cbe68387071a02340c6828b238a4e079a1c8c35f072230746198c0d162a0cec38382fd0f6b497c0b84391821e0e741af8391165e2d2c5a48b370e060bf480681d516460ce43d9c39704b21f4c44487ae87230e741c881710f021e0c396872f100e1ecc80681d50f6a14cc24f47b584b231aa1c8c39907220cec1a28d011a06341c6328533096e075494a47758a4a15042a38a4d1492079e2a892c8834f06e406780cd0052009c0c581e7034e024409c839b24ce1ed451b831914a200040098311147a0c2c51f8707201e051c3ba87190ebe047426c8a25075e0e8c17b8b69072a18c431b86351492294c2a386e6a01f0d847554b698372033c0668029004e00ac0c581e7034e024409c839b24ce1ed451b831914a20c4451e8a43144a0e8c17b802500020cfc19b8a3924c2051c2518775148a1c643af811d09b22d7452486370a5e12da5aec09109de03f4007824914760264523848907b64af411684188f6b0e8c17b8139002600041898317061a0c6c5778b6316c22dcc0818b6d0c6e13741ca833f066e2d740a384a30eea2da438c852f0ebe12dc08e43958e0e0b0c3e1872b0fa621c41cb82e10d29069e1ca900f07420e741cc818b004e009400980110372033c0668029005604e40f38b79034e28940de8a43146e041c524929714724ad452287b5068e4b04529854d030d1ed63da929aa583031c95a802500260044013802b0372033c06680290272062c0f38b79034e289451b900f07320e741ca929701154ad60c58027004a004c00881b9019e0334014802b0272079c5bc81a7144a28dc8078395020e292407d8a430122123c00792c1148e0f6c95e81f703e64ad418e8389258715b423752b5800229040a3837b0eea295438c87030ebe04742ab92b5091e11ba960c39d14860264929838503e6295412285e32577180c52752b58ac2293429392c8a52f041c0c58a430272075412385dd079a128e0de854b010a061a1cac025002600440dc80cf019a00a4013802b0272062c0f38b79034e290c8078a3d0872494c04c8a4709120e841ce8399144a06f451b80c7072a28e419f9297149e4ad495781870a8e152c52487b514890e5680783990316009c0128013002206e406780cd005200ac09c81e716f2069c51281bd2576292496181870a4a15042a5854d149a291452983950e0a18e496086b30daa222c396880709454b0e0c58027034e009400980110372033c0668029005604e40f38b7925762924521900f0872494c04c8a4709120e8451281bd000206140428a450a5e0e54960831d258629541c48703059e046c3af87190eea05242a992c9149613a42b3859ca59313542bf849f258f207c962c88910094b0e24483a106be0e042b68a3f0b3a3aac27a870714a14b061af80011482051c1ba837b0eea28fc52a871905f21c0c3af8397023a1f6426a8557104b1cc4412857e88730ddc9608a40872b14bc807835f034e009400980110372033c0668029004e00ac09c818b03ce2de40008395066e29040a3837506f60ddc3ba8a3f14aa494c38c80990ebe047426a85570cca15fc40e881f0e6a1cac44987fb0de210e42818840a577403c1d0818b004e009400980110372033c0668029005604e40f38b79034e28940de8a43146e02442a384ef01fa003c95d831d2582494c04c8a4709124af42ce81f70ada0e22960c35f06fa0e1451f8a55257f1c0c75552bb804a004c00881b9019e03340148027005604e40c581e716f2069c52184ef201e28dc04880011482051c1ba837b06ee1dd451f8a5524a61c6404c875f148e047424483db257a12c4332841903f2179411386892259403e0c58027004a004c00881b9019e0334014802b0272079c5bc81a7144a403c5218a37020e292495c8a390f624aea3dac52f0bee1ed295ec3db00454aee0128027005600a451b8a2506aa06f41db8299002600445218107257209323d8c70d0e1e1c445298a51149e14c41a3863309ba17d4252825d100e21d43d852b9853e379c0ea8085048e4ab62ee83cca01f062c0138025002600440dc80cf019a00a4015813903ce2de40d38a3d148628dc51292ad066a0e941ac835d030628e452987ff148a0ef41df8a4903c618e4123900f0bca196a95bc4d309d213d42778a4b14a2292418086370a6212da3ffc5350bf21ed612e843b0f6a209c3ff52ad83720334013818b03ce00940098011019e00a4015813916f2069c51e92ad144a06f45218a37018e) (q (ReplayFast.packedGroup 6 0x16f41044bbd873a031c043808903aa08f412384050886437c870845104f62a1e5238095150d2dd63e983969587069c008900103b249da518c1d90006069c01380c70022004c5de8b751462021c7fc8ddd15852dd67328b751bc12ef60098011034e031c0a8829f03b204441de80891bba37847fc8263076d29c60ec8003034e00ac01380cd037200440098a7106be0e641d08bbd14860254541838506ee0df465d8b0a977b07640d380c70022400492d810a970f1d8c00781f304892c6630b860e961f04645524a7183b2069c0158027019a06e4008801314e228bc0848b4b14ee07547328a3094e3076400181a7004e00440098a7102112b2e2448c210b3929c6063810b14e237746f08ff915870b241db8ffd053208847fd82eb05b22ad651f8a7f812a29fa538ca71156a3992538ca3114e12ad60ea8a71877a023a518c1d51cc649aa0ecc025249213cc27b81d9073a401c1e585b3048d0766012924909ee13cc2ca85930b1606fc00181a70056031c008801303b203cc087926b010e28c414c850902c60f1c213844a9463492427980f3021e28c494341d9a49213dc2798595037e031c0ec42d181e605820a7cb75029d076616881d894630d2c0b045098a12026404b8b868a132ef404a8c8885a3492427b84f301ee054414f900d03ae0f2a0ecc10f24d6021c0a7417f847a091c2dc820882a3021c9448ff8829f3fe40ec83ca8007069c0138029019a033c0dc80910022004c0dd800302a20bdc1cd9267035e153c2b2856b0ade15c40bf814f029a0b445398a6b14d2297c38183670d6a1424187830914de296c32f83370f931bc495983968a1329cc3818a691646299c52e900f020e296a168c3ab07360244188830b06322bac168800f072307cc14142d1837228c4939900f24c505fe04881bb073606bc2b8856b0aca16042a783af074606e40bf8a2714e629ac53487030a5a2c8c0b98a670efa1dfc39a872b1026207c2bf84d90a1229bc35686af161e29c20bfc0910736499c079927482a3000c0dd802b004e00a4048839107060b440a88a6114b20264532856f091206a40a68b1882a30b441c8838707060dfc1bc83a106be000c0dd802b004e033406781b90122004c3e4856f035205340a88c0115962ad45418aa116162b0c38186b50aa605fc605859d09a6308c563866105fa1bc444987350fa221bc1cb8695067218c493d8a76984713c42758abf16462b02605c48b0c0a2b12600c4891633301423747c985a20e441c3838306fe0de41d0839d0006069c0158027019a06e40488013004a49cc951928f24c61c0c8078a310f92160c2c2856b0346300494f868501f628a65e390e68f93009c00183910706004c0dc80cd06f2498c1bf9273070e4a3c381900f146200ac9518025073a0b441d081bb012200440d4814d0f9213a427a929f0d0a05ec94e90108f934a3c93987c91452308c192848f0cc22c62192c685064a003a58cc10702f6302c8084a2982fe16723e4c5e52522091435486410b7a0824345832587be1322168c391070e0e0c1bf837907420d7c00181bb034e00ac0138029019a06e40088a2914c2289c5398a5f14ba2964381833b013205c4532877d0efe15bc24487350e561f243e9839705fa0b44537832509ea1ad4358859d14d614fc5384a2987220e1c1bf837907420e641af80030376069c0158027019a06e40488011004a2c6465d8a290ade31940d44a29870e0e0c1bf837907420e741af8a28997728bc5658ab515421c0c19d81710efa1dfc39a872b0f921f4c1cb82fd05a22b1c19286ad0d6a1ac45618ac90c8e14fc3714c6598ca03cc277810a98cb1224632859c98d718a43414c6581e6059c29d810a945306e493992a3251e498c5148703067605c43bf872b0fa60e5c17e8c230bca091c27a82cb2521308e56c809915212c661c8838306fe0de40018027019a02440088013163215bc6114b0b96162b2a611c1bb164206a2610c40308d130161ed800e964303cc0844b19837249cc9318a2914620be49384391800606ec01580270052033406781b90122004c0129267035e160c2c285870aca15ac2b78571163205340a78391164229cc5358a690e062c8c0838a6696430d541db926b0532092a342c6850b4a1a221c8c1b90722296c5398a6514be003c3818099201e296452e81fb05d50e46590870315d60e445654b2183722c8414c8a3124c6403c93982eb03ee003a590c17d076d0e462f2929108321aa431485bb0d160e4401082ea963302440dd81af0ae215ac2b285870b02153c00181a7004e00a406781b900222c645908a2714e629ac53487030a5a2c8c0b98a670efa1dfc39a872b1026207c2bf84d90a1229bc35686b50d5e192452f8a7106961b8a590c0130022033401381a700062c64590809124ce06ec0d785651809302e0ec83cc980b03cc0b34c018bca4a4420c86a90c822fb62dd868a964302440dd81af0ade161c0dc834b076e0a7c14c8a2916422d2e1a2929302e12c8653a809914f12c66048926701e62c62575c7030e0e2baa58fc73310512c660018108961f19143714b0b8e06079a3afc1f105d50e462f2841924721aa20f3caa11532403c55a4003837606240d3802b0052033406781b901220044009802503ce0bdc1cd83a3075e0c4c18b830d0636499c0d7854f0b0215942b5856f0ae2) (ReplayFast.packedGroup 6 0x2a063e182c2944f0a640de8a5f154a0be454a8a2715b21c1c8078ab7069e0edc3868a8115b52a561c2837715ba4afc55b4a8f953629f4542ca9d02322a5c52fc37d14bd29f62b383d7099129d624482990e1e17949488a2714e61aa420c8629070a0df45f6425d812a06f40dc8091146229f412e84d30b06162c2ca84e909ea13bc5458a9115121c1c1808637164612dc546852f150a10e62138aca84bb122404a8199032e06e4048843915221c1c18088931516046455a8a7504ba1c345498a818686499212ec1bd04ba167253ac5410a8e2a345918a8884bb136418087070ac215b45468a950cbe1f245408aef053e0a9c53a8a8f067e0e5c3e987d50e561cb43d7887304ba291630b86968f930c0438387c8912712242b383d708dd10e604a8199032e06f40dc80910e1e17949488a730d5218c4545865d0b5e04646118ab5151a19cc54a870316462a24322889315250dc601280130022033c0668029004e00ac001814f057a069c0dc8091147a0dc413582990872297c51f8a4514a213d45134a45829e06f40018027019a06e400980010e0e0c048078a451482029c1a7874d076e1c74386876114a604741a1863509b20e5252fc29903e20a0a522c707037a403c520834f076e1c2c38892bb14a9289e0de870f0bca4a441db82470b620d640f143718372031c0488a3106e2494a449c3430a561abc2bcc6f10daa224c44a888486e328f495381bd0af22944180837109a6160c2c584e909de4adc525810d1492294c079863706ba061c25b92af0a5e1dd62518a4486e306f451e92a70af22944383848914e6292c51383710eea16721b8c3010e0e153c2b0856d149a295432f837114be2bbc52087c9866e1ad43e44aef837a0d3c1ba83b694e712240de856707ae167420c85470a964ab2513ca3d037a4a9c2bc8a510e0e0c042448a4b09b2289c5248637096e2c8c2928cbf1499289e5288a3f1496198c24481bd0a8e16742b68a550d0a289c52fc2a70c0a293a513c0fd145205ec5e390108af3122427a85e5252210642d784af07ae308c0868a49149629340798e7516450af60dc92492496040408184d30b06162c2c984f909da0af404a81970af20a645778a73144e297c17c830119bd29ce1be875e94bf289c52f8a730e0e34d408c8cde95df0d3c1bb928694e73aac5a4833719be18dc9344a5f999e04646814a279966046465e4579837214246458c8d18ee324c31b83010e0e12dc591852f191e321c213851b02f6112a15ed24909da13e40818101249605ac5e08bbf16f22e3c5e2863702fa0c04383857916464a1c5e1835f02ae2e9c19b9268829f000c0d3802b004e00a406681b90022053c17b82bd144e29845b38b1506260c6c0cb8bfd165e30ca513c2f706220c5c18c8a99148628bc6058ac6857b053c17b8003034e009c01480cd03720044009802514e60af451b8a27012a065c04b8a5914ca18943da833b068a297c1248a568c4b12241d783ab0e0e1c245378a6d05af177c31242bd875e0eb417b81b9018e024427b8313061a0c6c15e8197012e0b5c2448aef01e630140b184190b56308a577caef20263fe2577caef01112c5e2d681e095df0efc0f090e285af2ffc6228b2f162d0af65778b6116e62d8c1a0870702e21dfc3c0872b0e5a1f4c3e2839705ae0af2605c197165f0d0438387b49477026404b8a3a94e7053c18b830b06220eac1cd8003034e009c06380910022004c5908109022200341de80891ff23ff460582230505053e00181a70056009c01480cf03720044012814f14e629845b38b152492066426984f309f230ac61985330e0e2cba539c14f0006069c01380290372031c0488011002600949258a37012a065c0cc809714b229cc5324b4b86ee0eda539d24b144e28dc5a58a7301e6042c2778a37001e30140b192bd03f6158452e8119099229a2539cddd1bc23fe46ef85b303c2077c61182c9052e29ac1db8ffd0a5a0e141bb837d02e629cc52f8a5d0efa1ad416e873511261bc25a5d24b169612241cf83a106fa297408c8a6909d2159c1eb859d083211a42d584ad23912d2e244924b24da021c044829706a6110c644846c83b30924043414f8006069c0158027019a06e40638011002607640a78c21148602540cb8a83145e03cc5908cd716960e641d0838506ee0df465d4b4b9696379c53b4cd7810e09240b04cbf8ac21672518ca31150d308e244856102a22b2c2ce842709de0f32610cc21029e0764001802b004e02440128c23004a03cc5c346278e2212543134b8785322e1c00781f30479308e0798a31150e0584079810b0122308a644c5870b120eda632c62d05dd308e24484ef01e6058c29d856118460ec41d9859c98470d2c24484ef095e2f1c1664c21829e07645904bbd8ac21224561c42708d929c638886269463026404b925282a314ec29e83cc829f076400181a70056009c06681b9018e0044009802514e228c45218095032e2a0c14c815101fe053c806415182a22c2c54c8a2f15860442585c38506ee0df45854ac3868205c43bf872b0fa61d7c25684af15420be4923839715921c041ad86e694632b0c51881a7018e02440088025177a30848004c0b98162ad2610c489073a021c04481d5048e1014221846a977b2b0c51881d90006069c0138011002600945de900098170b6416e8ffb200a)))) (q (q (ReplayFast.packedGroup 6 0x10e618c830b06220ebc17b8579087212dc2928a4515522a7457284dd0c6e0e5419f8a7b066e092455c452589d229f225bc31906160c4417b8a9b154a2b64568870709ba18dc8078395156e0cfc1248a78887306f42588119148a2a9454b8aaf09ba18dc25b87070a4a14bc3208aa30ac210e22bcc31906160c441d781bd0a8e13bc3ba8763091229f42ce8aa9153a2b942b687070d0a2b9c80786610af22ae23b1cad301fa1d8c007477589de151c18c830b06220ebc0de84b102322a9454b8aaf09120dc42ce8aab0ada1a14559865f0f922a7c2bcc0fd0af205ec8088c05001e088c01146e386320c2c18882f70372290c51e8a3f14a21c1c80792610dc6292426e8637072a0cfc80446e38632294404880fd0dc613640078a4b0ec70f7c3d846e38a8e0c64528830b147e0c4451e83af07460bdc0dc80c70af22d7451c833f06620e5431886350dc6294a2bcc547074606f40c383bd05af092404542bd861609740488a3b156a2a1c15e809502322a0c4498a8a857b097451d8a8706162ad418c8311075e0e8c17b81b9148628f45288707201e498415e8a4909ba18dc1ca833f14720b5c2748a4b164612dc526852f02ae1dd216bc48914e60dc45258b2314990af651d8a8709120c2c55a8319075e06f4048854709de1674539856d14962954342866501fa0af40bd9011180a1d8c20c42bd8622439c1e08b5d03c509761d782f703720c4c18b830d0636097415e8199012e0b5c5fe8c0d18661c1c8078c1d020630ac26e8637072a0cfc1248be885af0c6c186831706260ebc17b84f702060b5c244837114be15e46018c511892313438384dd0c6e149c54a4a5f823230545fd8c111832149c26e8637096d0b5e17b8c4517fe303c61f870709ba18dc8078395183e0cfc1248bea857b0c6c186831706260bdc5b08b6316e61c1c807810324c22db426e8637072a0cfc6f2425d84ba2d9c04a8bf084bb09740dc84f702060af404a8bef023215e45fa42bd89120dc45b98b6d16e215e43838b2316dd097612e8095012e2fca12ecb5f01322daa0fbc14f0006069c01580270052033406781b901220044009802503ee097451b8a61012a065c0cc809714b2299415e82d70e021c343878c3514de041c52f8a6685af0b5c08387ff09d229a408c8a5d01f6003c52bc1fb25790af652d82bd0e021c343878c35254229ba15eca5b14c206f416b82bd14ce1ffc26985830b1613a427a8a6914de2c8c180863714d628c625b852f0872298a3ffca6709120dc42bc8a6b164629a215eca6109de0af216bc70705ae29ba2bcc489037a159c1eb859d0832152c19ac5ab07990b5e244870914da0a7416b42bd94c212240de85470b3a159c534811914ba0df415e83b7052e0774871817b20150af6530833506b20d7452b8c350ffe0ef4531425d83720244924924b0202040c26985830b2613e42768b6717fa30ac6198c2d012e18dc3838301164630a425b8c2f0a5e2b0c61341f7829e06f4001802b004e00a406680cf037202440088013004a0af40fb8a43012a065c0cc809715062af414c825d06aa15e41db837d1542046456080fb001e28a61f287b183e6008a2bcc7010e1a1c3c5648ac7020e297c55f425d853206f454c8b0b04ba0edc380870d0e1e2b249508ac684bb0d3c1ac824e83ef00940098011019e033401480270056000c0a782bd034e024412e87b10af213a45428095012228c45458119156a03ec0fb4579812e06640cb81b901222a242bc87010e1a1c3c0838a2914fa2b6456d8ad114bf13745584a298532297c387870b0d0a28a45548ae7253e2d22514c70f0e16166408c8ab3155e03ec32f8b2f14512916553811915bd15e614c8355037a0edc1c2837706fa15e45758a7514fa2b7455b8aa515b2198417e810715a213745478ad50a82157c2ce848f092a2b3456b852f0afe207c410872b0e5a1fec4398a45087529d61aa81bd05320edc1c2837706fa15e45758a7509120dc4083864115522b945738ab915be2b8426e929f151d190608c8aa716462aaa2bcc5e52522192432086a90c62191c53e865d15b62b7455b8ad10e0a15e2544c199012a06e40488a3111262a2c0838a8909aa2a34380870d0e1e2a4c5488ab18c6614c454ac57f258e1292546c48906e22a3459187050e0e2a4c548864725211ec60488a850f612a3e38185270d6a289e2bf8a270de115e619e86b10a6215e2542c0fb170d289e958881c8c830a642f292910c821aa412281f50d151ec60dc809114621ec42c180fb18011ec624488931496289c5288707020e29245918a4d06e20e843d892b9147107de602800f03ee008a513c4890e1e4a4432483710c8e29245268a530e0a2c8a1b8c1bd1561097601280130022033c0668029004e00ac001814f057a069c0dc809106e2065c0cc809704ba289c269859509d213d42778a8514ea297c14c81bd151e2aa45728adf05f21c1c31b900f072a2ae419a8b4a951f04645578aa70e0e0c0431b8b23096e2aac2978bbd154529d65698a5f161d289e14c8a8f144e122453a8a7d14be06f454a8aa915ca1c1c8078ab9069e0ddc1db870b0d0a2b9c3308b48952b04645578a95162a1c2c55986850cbe2d267438b2f82f6380258ac1bd076e0e141bb8ab3153e197c3e48aab1563150465f4a9586021c1c19a835d072e2ac43e986350e56) (ReplayFast.packedGroup 6 0x3384270871119f611fc39b83ff00ca02140418b3514220a543ff87550eae1d64395872d0e5e1dfc3b687d71046066c09543ff8e6e1c2c3878cfd0e1a33fc4498635196e1dd455983070e2233ec0578ce10b8a138423f83b3075209a40e481d507fe306c3f78293043e1ccc3d648938e161c3c67e877515660c1c446871119f602bc67085c509c211fc3868cff0e023d4c34c85f310ee338c39787ed07fe1cde3858775156602bc670802500661cdc50847758ffa1c2c3888cfb0e1e33f40578ce10b8a13843868cff0e020ecc1d48a39112604140818cb7166a0d0c18086990eea21c4134872b03922a02449c7fd0e161c3c67e870d112633fa51cc88d0ffa1c2c3888cfb0e1e33f43868cff18c617d47a988938c6a28e23bac0650e161c4467d870f19fa02bc67085c509c21c3467f87010eea224c2f98a110106338a51cc105196d223625787fd8e161c4467d870f19fa02bc67085c50e1a33fc67686330ff70f2c80385af1e8d1b8e388870f0e1a16a432886418b4a179a057c70b0e1e33f43888cfb0e1a33fc3718ce30be602bc67686331ea610ee2d783cc815f1c2c3888cfb0dc6338c23d870d19fe17cc29a8641004a1c3c67e87010b32165405784190b861ff44468a11052a187442a872b0ff610ec0378b35020e12bc65b86351ea52236385871119f619040128599076a0ecc07780ab015a31fc3038cea8ffb166432080250b2a02bc20c85c30e161c4467d86e319c611ec3868cff0be614d43878cfd0e0228e4032843b0ff61ff4395872f10aa223430e83930db218d465b852f81fe003a057c70b0e2233ec3868cff0dc6338c2f98da108f614d432080250e1e33f438083b3075e10145228f430b8e306c12382450b7e082451c8065087629243fd872b103e15fc0578265011502be3858599076a0ecc07780b3015e14ba51cc70b0dc6338c32080250b320ed41d980f114722842522c70b0e2233ec3868cff0dc6338c2f98641004a161c1da83b3075e0ea41d0801f07be06bc9438e5519ea2e9408a8ab28dc71c2c3888cfb0dc6306c32080250e1a33fc2ca83af1e5e17d46318737142200c452246e38dc63cba524c70b0e1e33f426c84e519ea2acc1ef8a3181f2003a449c70d0e1633fc1a485390e2233ec241829503721c3c67e8701076a1a6443888730e561cb43bf8757104205dc06b857f0272064c04880cd17491b8e385870d19fe29243878cfd0e020ef4676863309ba14c444985c30dc5224e386870b19fe0ef4676870f19fa18cc1df871119f6190401285f518c60ecc1d7824703aa196c30b8f468c831c2c3878cfd0e2233ec3868cff07660ebc44985c30b8e306c3208dc9048e17d42f985b318c6338c0ea83bd196e196c31a8dcc8c831c2c3888cfb0e1e33f444985c718361c3467f8a31009a01140258ab3142206dc241864119c614d42f98a3900ca036c3aa872b0ff610ea51cc70b0e2233ec3868cff0be637e40378a5a8c831c2c3888cfb0e1e33f444985c71836012c508804d1566011451c8a3114aa0ef41df8a570c82318c0368a5b966a296625e800e8c831c2c3888cfb0e1e33f42e38c1b0e1a0ecc1d482690c82075432d4a578e1a1c2c67f870f19fa33b4319871119f60ecc1d48df91bfa17d432d928d18c52956385871119f6120c3878cfd09ca06dc0328a5381b629463ab8a298e5a1db4096419b8e1a1c2c67f87010b0e0ed41d08539069215fc0bb8397033604e48ff4893949228a44494a498e161c3c67e8595075e0c1c51c8a45a4922aca449c70b0e1e33f467684dd0e1a33fc319871119f6224c2f98ce30bea318c38083b307521a64439872d0eae29146e287371b9a28442d482950cb619443ff85a504d207542f44a458e161c3c67e8ced09ba1c3467f86330e021a6443b872f0f5221cc39687570e2233ec44985f319c617d463183b3075228c43ff8269077e105c0e48f47043e196c0ea8c1a8fff01940418a1103721ffa51cc305060e306c0268ab294630a4c14a8c1b00962842514c70b0e2233ec3868cff077a338c2f988939b92105c7a147ff8906036a3e4c01b001d1ec62818f1a8f4b0d0c36c4775869214e434c86d90ee721c43b1c889110d1cde2cc83b50766020c07846e38d32128625092c510e11906386870b19fe1c3c67e8ced0c663cda312c7330ee515e63598e888a5f33ac2ad8ba48a4b14e40bc44bd8b1e0ed41d480f3030d12de1d483a112e60cca21cc3bb00c210821cac21118b50da6388870f1a9e17cc6c542f780761e6c16bc87d0e6d0af63d2825da41e0f4a0fbc70b0ada16720d3c4d90ab21c1c32f8373072e1f4439a880b0979054e14f81d50479053e26c870705fa0da433183970d2e2da43ea40cf961a05e2066c3a10b0e06b2001c02b004e00a406680cf037202440088013004a069c001814f037a07dc17b83af04ba054c51b8a61012a025c52c8a650c4a0af453387ff09a6160c2c584e909ea29a4537811916462974535830914b618dc51842bd89120ebc0de854709de16742b38a690232297452b81e781fa003a0a9c25d07460bdc0dc80c701220c441858319057a1b8c0cb8199012e10e45508abd15322b1c08c87071582079c5148153096e2afc26e8637072a0cfc1a18a771592128c2a682d6896f159c1d781bd0a8e139c16b84870b39054e0a9800e85af0e8c0de82d7030d)) (q (ReplayFast.packedGroup 6 0x3c40768017001e12f45a780f31cfe06ac5e7813d1a1612dc76485b9045e17c613e820485ab1ccc3ae40cf8eea0afc3d6870b07520ecc134800f0e1e35643888d55019e30f42e38d9f05260c14032870d1ab61c042cc83b510ae04e40bd8b4f01120d243da82d5003217c216acee7075e0e8476282d511270bac05748578e1e1c2c6ac87111aaa033c61e85c71dce39ec42b8ec512e612dc7a783211a15215e387870b1ab21c446aa80cf187a171c73d8587076a0e8400e8e510356388c0c58bce8eeb1c3c3858d590e2235540678c3d0b8e367c149830507520ecc15f87ad04d201943868d5b0b0e0ed41d0800d01e639ec72881ab179e06349238b4f00fe03d450d804f159e14960188dc4819f224c387870b1ab21c446aa87ad057e0ecc1d78247047e006442b8d290b8a367c23f84e1075209a400780650e1a356c3808587076a0e8429280f701fe03ec0288d47169e39440d580dd0a660d240678bcf0332388a292c2bf07520ecc3d6826900ca0ebc12380250eea1c3c3858d590e22355411f801910ae34a42e28f471b3e1384007870d1ab61c0466183ff06860c0434c887101fa1cac5a7877f0a49224e15f83b3075e091c11f888d80321fba42bc3a907660afc134870b00ca00943878d590e223554025804d14362b3c0dc82950906036c2728855860e29423d6c2bf0e161c3c6ac870d1ab61c446aa83b3075e31b42fa8f430b8a171c6948c3d008a091c0258a1b011e2d3c0458a58857f1c2c3878d590e1a356c3888d550f5a30f42e382bf18da077c2fa85ad1e850afe13282be8fa7169432947ad857e1c2c3878d590e1a356c3d686350c66330c6a381d5020e02323d6c2bf00ca0724387870b1ab21c346ad87ad14361f4c5a7808d0a720d240ea8cc3060206d494047d3857e1c2c3868d5b0e22355403f88548f5b1c2c3868d5b0e2235543d681d518da17d41658f528f5b1c443858d5509060a540dc82bf00ca07243878d590e1a356c3808cc306860c043d68acf05861f0c3e2872b0e5a1d543e9878101ae0e5c42b8525169d215e048870f0e1a1c2c1da817b020603341ff8bcf03223a0a3d6c70f0e16356427283010e1a356c1a187111aaa120c14a81b9057e01940e487010b0e0ed41d082c30f861cac3aa876b0fa6035c09483970122065c0d78bce857f1c3c3858d590e22355415f85c7187a1eb442b81d70e161c446aa83cd095e185c7a940458b3216541d983af008a2eea42cc0210489215e3d6870b0e2235543868d5b10ab31b42fa8f53105b16c491347ad8e161c3c6ac87111aaa0afc2e28d290b8e30f44158a1b0e1a356c31a86331986351c0ea8c6d011e1eb2415c599076a0ecc02580f0857f1c3c3858d590e1a356c3888d55057e330c42a882d03aa20ac6368b4f0bea3d4c08386331a8d20b679587190e1616b4387870d1ab61c442f485a50b6a20b41d783a105da02bc42c88571d920b6c7ab48578d9a3b04386870b05b6215c7b048598e1a1c2c7758eb10d9a3bd442bc6c3066225ca416cf2b0e2216b438785e910aa20b477748558e160afc1658cc290571c2c15f8cc31e561c346ad87111aaa16641da83b303aa08e463680f1011e286a38cc5ad0e221c3c2dc82270bd10afe79585ad0e1e1c2c6ac870d1ab61c441d783a1056a18d415f8f530ca63bac2d286290bd23d5c113882b1d910afe387870b0e1a0ad479585ad0e2235542cc83b507660ebc1d082bf0ca6169431485e90bce08e411380f105da286c05781b9052a1c34387870b0e2235546ad85f518da0d0c6ac85950b0e3b8c1558d0b0492325c0a78d4b080a131a15fc70b0e1a356c3878d5906020d0c31a82b51e5616b40e4899913361c0442a82bf0f861cac438869909c234a42cf81e10bb21c6242acf2b0e1e1c2c6ac870d1ab618d44cc899b105a1c642cf482d875e0e842dc85b51d9a3d6c415c2ed0f3b0b6c0574719905a1c643f0879d0e1e1c2c6ac870d1ab618d46d183431e5616b44cc899b0e2235542cc83b5076617a42f3820b0472089c1f980f11d9a286c0f581ed052a053c1e984051e151ffe415859e8ffb12bc1ff47ef81e6003a3d6c107169d1dd6387870b1ab21c346ad86350c66330c6a38107020a2d3c56781b50a720d240bc84e5060e04b439bc77f11121daa32dc72f10b117c600e80ee811f05ac12985f500da023c6fc45ef8be216842f7465590b61fb21ffc65b0b4619520cdc3b3075e471c12240af8e221c3c386870b0e0233fc67d8cfd015e338423f84e10b8a1dd455981b7060e0ffc631828f0bea187442b872d0eda04b40cd80650e161dd455980af19c216641da83b3004a00cc0788a1083371c2c3888cfb015e338423f870f19fa17143868cff07fe318c2fa8701051e187442c872f10461f5c42b872d0eda2154395877f111a3d4c31a8cb70eea2acc18381b70ffa1384083812903362cd21ffc70b0eea2acc3fe871119f61c3c67e80af19c217143868cff0b320ed41d983af0752224c31a8cb707fe338c2f98f430f5a09a407f81070e6e003c0448025006e03bc60d801d02a51eb6388870f03b607542f847378e161c4467d870d19fe17cc6e4870f19fa02bc67085c51e861dd4559830709c211fc38083b307421cdc30e828905260a5463f8c1b142208bc06e82828e6f06dc514885687ff1c2c3878cfd0eea2acc18381b7015e) (q (ReplayFast.packedGroup 6 0x15dc06a85b70b5a10142f340d59b5e38f4388870b07660ebc728824501a9064e71e870b0e1e1c446ca8a9315d20c1c0db80650e1a365c3808cab04e209bc1368e05154e15dc0e4826518e60d1c3d940d5842a316a040c07f0e161c3c3888d9515262ba418384e5036e1c346cb87010e3a0094095800f0ee21cc443c80810b861a6431986351af203fc66540818e161c3c3888d9515262ba418384e5036e1c74012812b0eda1cb4410876b0e561ebc3bf858707420ed406a81af17ca38147228e3d07660ebc7288081047e0e5471c40818e161c3c3888d9515262ba427281b700ca1c346cb870103920994639834704b2096c14682130fa6287c62d82bf0096020469d8b5907ea14e40bb81930afd1c761d080d507660a0c54f40d59c7a391454987110e16271455c826b01aa2ac42bb85ad04ca077c10581eb0f3e1c74426860c81ab024403f870b0e1e1c446ca8a9315d20c1c27281b700ca271c4e2802501ba04ac50f804f00a21db410583f30e5a07ac3ab87a301aa1c9423b87e707a12ae6385871119562a7c553c0910e161c3c3888d9515262ba418384e5036e019401280dd0256287c3b682870e5a1d5c0694a9f8aee1b8e132824c8aef36bc71e87110e160ecc1d7823d1c72083c62d45358a6a15fa23ec00d0e221c2c3878587076a0ecc1d783a1003e00840d78245047a2f942db85ad154e179c6c28c05022a35b404b8e0487270a44018870b0e1e1c446ca830709ca06dc38085990b2a1db43d388730256065c20c85c3043a1a5c0f2865d1555065e00687110e16161c1da83a1180a007c6b68dab035e025c5f2407f8e161c3c3888d9515262ba418384e500ca1c346cb83a9032e0e4c1a48343068e2d646658c7302f6041c251807f057e287c23e8a53006600c469d8c5b066a01120cbc70b0e1e1c446ca8a9315d20c1c27280650e1a365c38083b5153e15dc29c85310a6a2d646bc82bf02f6041c0428081199631cc50f8635051a1b8c0668be5032e1a642e18a53006600c469d804518b5294e0db8a52956f1db443a8756832f06dc43988790e5a1cc43ab87d50ee2035c1cb819702511b8e386870b0e22365c3878d95020e332c31a8ae9003e005c00e83bd156234ec37180331b992a7e385870f0e2236545498ae9060e13943808a9f003e005c00e8ab10b862adc34b86990cba18c45558a9a956f1c2c38787111b2a2a4c574830709ca06dc032870d1b2e161c1da83af074221c443c872b0e621dfc3b88a8502522d640bd889383562f940898892956b35e40838cca956316642ca83b3075e091420c899895571c4438585950b0e0ebc1d084cf05e6361408b80ae953f1c2c3888a9315d216542c383b5074206bc5f28a9f155604546c28aa709912aae385870f0e2236545498ae9060e13940db80650e1a365c380858f0b0e39240948a9b0ed618c4395877f110e2a1436a8b590d5a05ec28f8e350a06363a54fc443153d2a9e388870b0b320ed41d983e500360f7c6b680ef1a76287c01980971b552a7e38587110b0e0e841da81af17ca2a4c574843b153604546c2842b07ca29da54dc70b0e1e1c446ca8a9315d20c1c27281b700ca1c346cb8e59025218cc31a876b1af2332c39581070efe2a145ac4a998b5a179a54ac70d0e161c446cb870f1b2a18cc31a8d79020a332a3e3c8950f8d2a4e1d983af07520e8494380650e221c2c3868d970e1e3654549800f0082010c53d803d002e316c2f78a5717ca287c1828d9f1ca2388c14881970316491c73d817b16b12a4e1da870d0e161c446cb870f1b2a1c042c78587074203cc07c80f701ea06ac6bc8ccb07fe2d645f285310c660d0c6d18a851d061e1409f87311b1e223c548c51d0d5a1b52547c3070d2a04b443c8a8d904e1dc2524c5c914912a2e29781e0951300740074a85869205e23d2c6350f491d767778ecd075e0e843ae8e5894bf1cc40db877102591d76175875c94af1c443858a570b8a297a52bc7110e16295c69d45258b8e1492541c599076a0ecc05680ec95031db443a882094fb1cbc3ac4a7b8b2a161c1da83af0742492400b81ae94f322543c34a778b2a161c2644a758cd61ee4431c87f10c529ce19091e294df070c0e38e9094d71c7c0054a67875e0e841754a29838a47c23e9c7110e1a1c2c3e98a291b2d2996329852f0ca1298e00780f30a39297e2e58c5a94b716c40f04a578b8e30da52ac70f0e1a040c08083fe949300d46e24a458cc6361251cc70f0e1a1c2c6cc86631b1128a62fb8c749437003416585b1021201040f047d38e221c2c3e94a1187660ebc1d483a100324a1a4ccc7110e1e17bc3858d9515d2316c69d85cb006e371242bcef323de3b423e9c5f30bf231ca15fc43b057d03ee387870d01fa03ec1ff46e38b521c44387870d0dc6179c08387d2887712bc21d47b5875e0e8417747ad8666094215fc70f0e1635643868d5b057e0ebc1d482cd198618d479b4775875e0ea494c40cf882e0f22047c2bf0e161c346ad87111aaa0ecc1d4826918da17d40678a1b011e2d3c25e800f0eea0afc388870b1aaa1c346ad83a9076609a463685f5019e286c0478b4f097a003c6fc8ea1075e37240648e27003a08f4764820f18791dd677583af0742006476482eb1caa1d7616c80ae819f0afc388870b1aaa1c346ad83a9076609a463685f5019e16642c383b50742) (ReplayFast.packedGroup 6 0x1a5212ec70b0e220e842c3803f076a06ac5f2813d1a461c346cb83490a721c3c6ca87010b2a0ea419986ad04ba35e407f80f919962ba431a830109ca045436a8d85110e132c395865d10e21a5212ec70d0e161c446cb83490a721c3c6ca87010c66137412cc6d51116066e39688070949011e38587110742161c01f83b503562f940c5807f07660ebc1d4819b008e0afc2158a83143e01bc6eb8017003a4a1c6d3823d0e3a2ba2023c41b0e221c2c21380471ad9066e01f818b02d616541d7819b04b2492454a8a1b1c550966388870b138e271401f813b0b320ecc1da807f01da287c0c58dd700d2002c38f87210f7a003409e816b15d2042408982b5055a384a0cdc7110e160ecc1d783a90742005c00f801d250e2ba4558811502262aac2d68d85015e16d433c85a6808f1c2c38883a10b0e00fc1da81ab17ca04ec0c7818b00fe16641d983af0752011c442888711161cd4395872d1002207c0cd8017003a03c4943823d143e2ba462d83931331066e386870b0e22365c29c81b500fe271c4e2870f1b2a1c042cc83b5076603b46eb8e0b143e005423b800b0afe115c39384d909c20972023c70b0e2201fc3868d970e1e36541d983a9008e09a463981770326332c31a8ea504ae37f20bbc3490a721c042c785870c622a42023c70d0e161c446cb83490a721c3c6ca8701075e0ea43d286d9252a332a01fc0470e561dfc1fa8e550e161c4403f83a9076600fc1348c7304ae38e201fc19b008e1cac402870d0e161c446cb85390e1e365401f83bd0a6a35e201fc70b0e221c346cb870f1b2a05dc31a8ccb0aee066c023872b0f660afc3bf8539036a2a1403780ff143e00fc00741778aee066c023872b0f660f0415f88870efe1c3438587111b2e0d2429c807f0e021b540bb806f143e20ac01f8a8a82ef1ab4386870b0e22365c1a48539036a01fc1d483a102ee04e419982591bd91ece386870b0e22365c3878d951af218cc26e88050a7212920cdc19b0f5f16cc1e547a988961f4c15f419b8aee0724023872b0f861dfc386870b0e22365c1a48539036a01fc3878d950b320ed41d98a850586332c3d48a1f01da005c3d78225047203fc0cd47af820a01523d4c7110e16031c03687a918e50b0e31a830105851ea60ea876b820a015a2bbc0470e561dfc386870b0e22365c29c81b500fe1c3c6ca8599076a0ecc0788a1f0aee35e43b5863519962a140368c7303aa1ea408289988f5301fc38587110b320ecc1da80f1143e1c346cb8539036a011c395877f150a01bc0478577077a35e23b5c7110e16011c39585770ca635e238ec03118b5194e2578f368aef1c2c38888050e1a365c29c870f1b2a14d631992a487eb1c2c388870d1b2e0d24040c539036a05e2023c70b0e2206d43878d950ed6011c57484e5060e04a2023c70b0e22020466588710e1e36541d983af07520e8494380f7152a041472c8d7905961374023830518b601040074047875e2a5403f8ddb07660e841d492870e161c3c3888d950e021a640238a1f00da09a46394047808e012452b42c19b0a198c05740818e1a1c2c3888d970e1e365431a82b50ffa396203fc70d0e161c446cb870f1b2a01945498ae9036e139418382c107ea0b04386870b0e22365c3878d950102332c31a807f001e03ec72c42c18e1a1c2c3888d970e1e36540408ccb0c6a15dc5f28a9315d20c1c27280650e020ebc1d08113015e0bbc32e869510e21cac3bf853516b205ec16045798b5e194a29ac1b70a722a12160c70b0e1e1c446ca8a9315d20c1c27287010e1a365c0408ccb0c6a15dc5f28113015e0ebc1d082ef0cba1a54438872b110e1f0c1a1807f07520b0400780fb01fa3a0c6bc85310daa1ab4190825a851704fc2bc42139cf61a3c743408181021c4438783af0752084c14587190b721c74166428b84260ebc1d4828b059a11d62d9872e851701fc04087110e16084c2cc87af0b2a0a2c20c85bf040e15dc5f2870f1b2a2a4c574830709ca06dc3868d970e020ebc1d086310b5e0bbc32e86290d021a5432883d710e60ef46b6872d057e156c23a88210a690d1e42d87a8851700941a3828a8e5f09940ef428b8e161c441098c5b010207943878d9515262ba418384e5036e0ebc1d482cd039204b43b782650e5e31cc3d4828b04351ebe03f8a9300aa2662142c70d0e161c446cb85390a622d640838d7884271c2c38883af068e49ec63983a9059a07242bb8be515262ba43868d970f5e35e42988a9b050a084a3d7c07f0a5d0d1e165870b0e2215dc5f28a9315d21c3c38683af074216bc3ba86510c520bbc0578113068d1db6387870b18d50d1e385870f0e2236542ca85871cba132c52242858e1a1c2c3888d97068e15dc5f280810e1e36545498ae9060e06dc032870103e232ac1b782850f651c9643a876c8e3b16a42f4457780fe003c079826e87eb2d6429c8a850e6e04a21cac7d5072d09be2c383b5074206aa12dc3331a4509661908d22810301fc385871115262ba4040800f0e221c2c2c383b5075e0e8407988928427044c0574193875e0ea416640d59d9a3a941078dcc81030ecc1d0819301020a0a069c5ab0bcd020603f80810e161c3c3888d9515262ba418384e5036e01941d983af0122035401280dd0256287c02780510eda1034396823f0eae0994069828d18e5035604087110e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x33fa23ec01f08ee11f2285c17104b21c34385870f076a161c1d08a650c52142a2adc00f0a6b03cc199451f81ee003a285c47717ce003c07981aa82e310ec2218170871718a42d485b50b4d05ce2ec85a682e300fc385870d0876020c5118483052a02145ad8065076a161c1d0817302721fbc079838b08ae35cc0b8847d835e2f9a22bc5990b0e11b21c5c3b50b2a0ebc00b8137095e042a0b8c1b9012e156c06b87530eb2225442d87870f0606741c5817082e71c3438584571b220ed42c383a102e606ac5f344578b1e161c28d4173807e120c14a81b90e1a1c2c2cc85870a5a04fc0b98e710efe22243aa80d708a602442368d72832f00fc386870b0b3216541d983af048e10646308a491a8103ee386870b0e1e366401f83b50b2a0ecc1d78021003608fc09b8c610a4a2bb2023c631032e1fbc032870d0e161c042c78587076a0ea41d0800f01f606ac22b8c75164e0d240da853902f21e14398888f0daa1ab4199851d008d115e1d08587076a06ac01f870d0e163cbc2fa8b5b17ce11dc314845688ef1c34385870f1b3216542c383af0742132c1778d89015e198c08c8e5c88af1c3438583a10b0e0ed40d5803f0bea2f9c387843b0b1e16ec3418a671cee393409f818b1b22387c28d842707eb09f406241978fde065a1c9c40707910976386870b147209746c442c3904e1e12160c6290b4d0a2e388870f0b6e17a2142c40700a909be51c8d8915da097608b8e5c832f0ea41d08197066600fc4b9862b033616fc2db8ec50c2e3b220cdc5af0b4d065e2c783a9076a061c386870b0336065c13780411d1209745ad8b570d662d12020c04116ae2d140a28b0884bb066c0cb843b04a2093c01f870b0b32163c1da83b307520e842258269011e033414187190082097473f404180822ee409f8d2084bb185c73d425987660ea42d8826883371c34385862b0d85065e2c785870a39023e230842e80ff1ccc3c640478e1a1c2c63a8b7f18e20a2c6344045880e014a020c143027a2f8201fc7110e1601fc01f8b59097a01143e4807f0e161c4401f8b59097a003c385870f0e22365401f8b590082011c52a8ae9036e0114012870109ca2a3c32e85950b0e0ebc1d0801905e6133c1604047808a010402380190eb9011e03f870b0e2200fc52c8b58808b010403f8047008a37f2023c70d0e1e1ff43858711007e2d6403f8a55097a011c007870b0e222ba42cc83b3076a01fc0788a1f08fa316c4cc8031032d011e388870b007e2d640838d79050a1c3c6ca8a5515d20c1c27280410e0216642ca85af094a0f2c40284190e56170c4388698808b1c2c388859907660ed403f80f1143e01046e680c91c561c2c388807f008200fc5ac84bd001e00743ae40418e161c4401f8b590e1a365c3878d950c6618d455a403f80fe1c3438587111b2e1c3c6ca8599076a0ecc1d783a9074201040789287143e2ba401f82bf00de369c0188c5b087637f431a8ccb008a1f4c6fc404587660ea4946403f8b3201fc01f858f08950106386870b0e22365c1a485390e1e365401280451af2011c0478ae909ca0102047c047007e1c3438587111b2e0d2429c81b500fe1c3c6ca87010b32163c1d983a9152a041466581750f021e1439687310f8a223c16186d9039209a43d44047807e1c44385858f0b0e0ed41d0813903562f9409f851b1b1d011601f870d0e161c446cb83490a721c3c6ca87010b1e161c1da83a10c661374022813903562f9409f8d8f0a3e1ab412c40458e161c3c3888d9509ba066a01fc04701e600fa020c1b5060e04b439b8174807f1c2c38787111b2a00fc6bc84dd0e1a365c3198045008e04e41a48539036a05ac3808175001e042c3bf804100861cac62d8a5710e20c1434c403f808a011c01f80f30e221c2c2ca8587076a0e840078017003606bc2648be51b0a04545748a950ca5011602380f307ea1c4438580470272115c6bc808f0e221c2c023813908ae35e41c9870f1b2a0ecc1d083a9075e4a1c574830709ca16641da807f01e2287c12e8d8f0a2e1c346cb83490a7206d4380803102ea316c3bf872b10e201142e186990d2e18c432e862e808b011400744578e161c3c3888d9507660e841d483af250e2ba4272819b8e1a365c1a48539036a066a1c9c70b0e220ecc1d083a9075e00fc9438ae90b320ed403f80f1143e16542c3800f07ea023c0188c5b008a11f42ec84c90726361408a8be4811f1c2c388859907660ed403f80f1143e369c03783bd011d0fd6385871107660e841d483af250e2ba42cc83b500fe03c450f8d3b0066370212ec4fb04b90e4e2c383a1076a06bc388870f0e16165453d801f003a2ba4264868115550976023816b0b0e0ed41d0842f01e6058c0d7825b816e003a0bbc3af07420bac2de82ee808f106c388870b008e363c38587110742161c1da81ab17ca155409f870d1b2e0d2429c81b5075205d43be87351026142c35686b304b5011e386870b0e22365c1a48539036a011c12e8ae9152a05d474187850e62223c0bb425d8e161c443878d9509ca011c3868d97069214e40da83931af2066e319817503361e02023c25d008e003a1c9c70b0e220e842c3803f076a06ac5f2870d1b2e1c3c6ca87010b2a163c2728307022a044c6c280af0996147432e867f0cf21ab42d382ad0c6a332c2d98774855b0d2429c86d50ee6) (ReplayFast.packedGroup 6 0x5c407f85c718c2040400f87ef075e0ecc1228101003e0f3c386870b076a16542c383a1035604dc5f38aed03660e441eb83f481ff040400f840702e21c3438580ff18c2040400f83af1b3e1c3438583b50b2a161c1d087ef035639440f3870d0e162f9c080801f079e0ebc1d08113072233fc1eb875f018903fe0b885b30e1a1c2c3878d99007e0ed42cc83b3041607840ef851f15da149451180f10106003c07f83cc82e31c34385870f1b3200fc1d983af048e31842e3804682031c34385870f1b3200fc1d983af02e2065c08081991c4617142e38d4118c2101c12341998e221c3c2db80d3880a034a080c17102021014080819702e21c34385870f1b3200fc1da858707660ebc1d081990b8e3184123804b009a288c57681af17ce025404b8cb11ae646bc1eb85d883330404386870b076a16541d7819915da07ec09b4047808e3d1c74f870d0e160ebc1d482cd1dce0aec66641fb820205c4386870b076a161c1d08049144606bc7288be70316025c73d8d7301e630120ccc1fb004a06620fdc1970e1a1c2c3878d99007e0ed42cc83b3075e03bc1238258833305c42038dc4820305c41e7870d0e161c3c6cc803f1a8211fc2e284e108fa0ff43f6885b0ede12f46cf810115da0c1c09641018e161c340fd8ccd007e1c3c6cc8d410b8a11f425e8d9f08fe13840b883cf07fa1fac43a88210e020ed42c383a1020a04040d78e511af62d6c5f381990a6615fa0fdc47d007e1c34385870f1b3235042e284bd1b3e011c7a3847f09c205c41e783fd0fda216c3b781fb060218dc0968d7b14622bb225ec70f0e2205c42db80d288fb1c343858d41076a16642ca83b3075e00940778a230066079e09b8aec832f065c385870d0b320ecc1da81e701de288c0dc8171079e16542c383af074204dc0d78aed17ce00cc0188d4118c20e441eb8d7308fa025c70281130ebe33fa1c8c70d0e161c3c6cc84e5060e011c1d783a11b1204542ac8e5902521da444a880b097e19743478a391ca233fc38c82f2832f00fc0f381970c2e37220cbc1e702e23714202819683cf079c2038170864b0c1410f41e782e207ec386870b0e1e366401f83b3074235042e281971c46079c02982251d8a09c41c841e783f60ed42cc83b301da16cc3d783c9010614bc0f141978e221c3c2db8a9882e31c44385870d0b320ecc1da81e701de288c25e81970b561c3c19285b90bd216542c383af08de11f40f88a77026e1a140b88aec897b1c2c3868599076a079c0fd85950b0e0e8425e84190e321fbc0d6871c897b12f4385870d0b320ecc1da81e701de288c3878d99007e35042e2850b1c4637140648df68a171c6419244bd83f61c3438583b50b0e0e8425e850b17cd12f625e859907660ed40f380ef24561c34385859907660ed40f380ef1446161c2348d73012e386c2278e16897b07ec25e800e8a171fbc0d644bd8e1a1c2c25e83b50b0e0e840bd850b035a2f9a285c03f0e1a1c2c3878d991a82171438880f514ee2bb4285847704de194c2d185e6897b07ec386870b001e03d4576870b0e1a16641d983b503ce03bc5118065007e0a54241870f1b3213942ca830714a600c463083a10b0e05ec0d68be7083216ac07e8a770aee472423b868503e211a423e41e78e1a1c2c3878d99007e009433f85c50b8e3504630871f009a012c5768a23060e13942418a530e161c3401f870f1b3219fc2e38c6103ce089419241e780ca00fc385870d0e1e366433f85c51a82171c630804b144601340fd804703ce064c08684bd0221079e386870b077a356c03781e716b519fe33f84170a151c7e01f870d0e160a4c14a8c610096288a192c5990b0e0ecc1d083248e3b15dc5f3467f8e1a1c2c2c383a1076a06bc5f387110e1e142c2f7822f0aef1c3c38583af074229dc175868508ed142e386870b0b0e0e841da81af17ce07ec7118e5103161fbc73d41fb8b0e0e840fd8019003616641d9832588de0a0c23e41fb8e1a1c2c0fd8d41076a16642ca858707660ebc1d080ef14460c940108137035e2bb45f380331b5602541c8c28319610c9601f870d0e161c3c6cc81fb1a8217142cc85870722388c78283251e3e11a42288d72872316641d981fb0e221c3c2c383a10bde11bc1c8847d8e1a1c2c6b9803f0c0e32c2192c70b0e1a16641d983b501de288c01f870f1b3207ec6a085c51c4637140cb80c90b660f242218df683f711f4386870b03f635ca12ec8270eb507ee006870d0e1600fc38785950b0e0ecc1d0860719620a0c50881fb00422bb467f832504b911f62cc858707b611ba145c2950906035a137c70f0e1616d434041718e1a1c2c1d783a102e10976267825c84b3288c2928c6082e30bbc2bb40478b5e011a07dc4af0795011e0b880fb008e1c2c386803f0e1e1c042ca858f0b0e12bc6bd86510c5618a42638d891e5e298c6c88d9d0c322c8a07dc1710e1a1c2c1da859907660ebc41682590042007c00d823d01de288c07d85a905150966385826f0e1e16542c3825909921a140bb868084df18a412cc5870b2a0964263870d0e160ebc1d0826e84b31c3438583b50b0e0e8423e41718e1e1c3438583b50b0e0e840b882590a1612bc328862908fa1c3438585950b0e0ebc1d084c704df11dc1778be719fe29ec13746538e1e1c3438585950b0e13240bb85d999fe1a1412e457784ba)) (q (ReplayFast.packedGroup 6 0xebc122801b04a216ec1ec83e305da1fbc25b8ed11d923b143ba86170ee105de29a8091019a16fc1d083b3050616ec2ca858702ee07f6265871c82ef14d404885bf07420ecc14185bb0b6e0ebc1ec83e30d663b147a5827105da0e42066c5950b0e05dc2de84c70a6a02442d2870d0e160ed42c781ff0d861b04198851b019a1e0c2c385990a6a0244237842b0b7a16e432981fd03ea092442b88210ea6115430187711e1d208622a8f048ca714d4048824d104248744388bd1012a28720ffc1770b7a1e0c0bb887304a207fc0fe85950b0e16f4263858f14c6161c2cc8535012211bc387870b085e194c3ae8f610ee71dcc6b1487382ee16f43c183a907420ccc2ca858702ee16f426385990a6a0244237887303fa07fc12488570eba10bc0af800e90af1c3c3858d631abe339442b86611ead21ce1d483a1066616542c381770b7a131c2cc8535012211bc126871d0eba10ac217921d02ba2084438c099013e27ea3acc70f0eb11cae388870f0e551cb6388870f0e59216e28b86c090af1c443868d5d1ac217d46374855896e3b02425c1c71dcd20d63578f5c90431c443858c990eb7327c3018ca28eb31d643ad8bf90b8a2fc2359c70f0d6620823aec45308aa3be2359c70f0eba46f4359482f978a324c04a8a189017018c8ea45359c3e202c2de83af07420bbc29a42b3838e0aca3f0c87f0fc20f461dc83d08a6b202c13e801d040216fc38585a50e1a14d436183310d8209342c3858f0a3616542dc85a1076a16641d9882f044a099420c80f10182109c1e4482f90161c2c2d2870d0a6a1b0c19885870b720ed41d983af0742091c0d5880b04fa093400e83b3075202f406e82688a6b202c4178535151120be40585bd0b7220ba29ac80b07520e8413e853504a120be7188e231c5a1bac417803e90431d7469a85c71859202e2d2870d0e16202c410482f8c2e389a3d8c7b11ced208641081769057163c40bc5870a3115de2bb8559102d20862dd83a1075e0bb439a8f3f015e1bac79d48178e1a02bc2bb86b119ed204e388870d007e36343588d1a82ef05dc38585a50e1a202e3618805866220064b98ec08ffb185c4e147e38f5a1f8a3f6c63318951fae28286f1102e209c44d47e78862113421547d38b420f2a3e2c6cd0b3e1adc38a882e8f870ee490891b48f670ee490d91b48ca71c3438586530ab234643578d168f5b219c42647a9815e180c67742bf8be60afa329c70d0e16194c68a46d7a38222020bbc1770dad1e960e391e282ef1c3c38585950b0e05da3acc7110e1e1d623cec1ef0e47002c39187a28f1b3bd416c8e608ebf071c53946d78e2216542c383af07420bb43aa83b9098e1cd43af80af19de3cec4b886eb0c06181436b8ed48eab0e841d782ed1e263c3c75a87551db11e1e3758867109a184a3c2c59f00161c8c41947839e021d7e3af8f3a8eff1c443bf47819ae2326c3028d688e3b1c44385871d19311dfe8fb9207015d1df613591f682ef05dc26486848eeb1c3c385803f1b0e171469b477399ca19846af47718e221c3c6c0866119dd1d7e25c8e4c8ebb1c443ae47358e6a38f442b82dd1d611766388870f0e1a17623aecc4f237a34ca390c70f0e1600fc52b87210b9234fa3adc5c70b92324a3accca717ee172c64847558dd61e723a9c70f0e1600fc6c385c718a51d361dc83d50e6f002c3f0887f0e2d1cce388870f0e6633e466e85c719bd1cd633f88568e671c443878c17183217146064731a40207b2396ccef1826171c678472b988631142e28c288e431c3c3858a5718bd1c7e375861287231c3c38583908e3b358c3028d5c87230e4438e86610cbe31ea38ec70b0e1e0e44057866319451c6643f884a8daf48440f746b38b8a314233fc2db1dc5194e6be86b11afd190e41a859e8bb3364c62c85cb1a7115de38680af19a61abc66a45598d6a1acc02345378a3e359c3588d648a4b16841e4451f8e1a1c2c6868d110d5e343a285c6090c0e00fa26ec82f239512fe0e29224897b0fcc23fc59f238a0f4223ec18b014e002c8ee874c88ef06d4181812c87fb190c32585a687eb0a84076439198fa4764650430186ba1b9215ec48f0a7a1672137c49701d9096638683150c8e1a9a0fdc3490dad033e2d580ce83cf16042c2844a832f13a42b384890b3905e60dc806f0a6e05e209bc30709ca15fc540812881ff18b4361404781fe011c0074101857a07b2023c70b0e1a0ed41d781010b2a005c09b8aed003a011c0cc85c30e1e36642c383a105d633fc0cb8117099236220cbc4e5060e06dc38081291c8238f43b882db104e21e434b40ff808e06642d5870d0e161c4438783b50b0e0ebc1d483a101e629dc0d58be708ee16d413786850bd218b43af87ac808f0404048870d0e161c3c6cc803f0b32165402380ff1af6137479585c50b8e3504630841900960134012871f14462bb40dc848310aa036207fcf2b008e0404048870d0e161c3c6cc803f0b3216542e285c71a82318420c83bd0096009438f804d1ab6288c576847b03720c1c2728a5101b1011e01f870d0e161c3c6cc80ff1a821714080801f008e16cc3f7803f0e1a1c2c3878d991a821714080801f075e0ea41d08197096e0ccc76285bf04fa169c6328208832f39ec77381010e1a1c2c69283211e9e25cc762817184fa094207fc70d0e161c3c6cc803f080e) (q (ReplayFast.packedGroup 6 0x25ee2d9825312f610c42fb83c907e61742533c451084247341ea4a63a42629663df91b094af0c2c1774a55892603ba528c2c903c518f68d8863d103e1eda522c0c900f528ee15a865694730864518c013039d288e1678208943f082c0e64a1d896211341f84a1b86b61b9a50cc3f3089a0fb2508c43109360f1a507c0c900221c6c3a1807a93330aec4b8d1b1112b47a40e94893802a073a0cdc62b0335222e0bd808c911316cc1e64887884222161f9888388620f22440c62b24652016079880490ff101c43ec01b00a121d621a842090cf17242ff485f88a20f5242ec53d14c5069e0d981a6855b1c141564137836e04da427c707151d210e0da9234907328ec5434837836a491a23bc4df08ed07ee38281fa904f06d4542481b862249aa407c70f25211a6638386988d2f1c1c34b4175836a05d2378c7030de11a5638386948da71c1436941cf8386073a1e9c3b907a5074e0e181d283a3070c0e841cd8386073206dc1b901b5035e0dc80d68c3b1c2430e412d836e04b2094c1b7025104ae0db812a8dab1c1436a46d98e0a1b62210c3bb0841108e1dd8422883f0eec20f4425877610923e7c827101d1e2e413878a80171f3c00547c18f9e1f023b3c7cf0ecd1dee40d877a8ecb206c3b2474790361d1a39ec81b0e79203643a880c900f21d44034833909e217a3bcc84f0ef1121643384849053219c421474390ce1d0a411c87f10711ce643f8738903f21f442e481d90fa20da2cfc8330b3d15fe414857e9007208c2bf47d9903e15fa3ebc81d0afd12164018484872f1f641cb47278fae0e5a005c72700151c5e38b800a8fd71c142a986af0a561faa0cec1b3033903660dc80d890e7071c8f242b1838e0ac20f6c1c503d907a60e281e883d707140f543d587720f520cfc1b3033d21c6387927c86031c3418043f583820fd2137c1c104dd0a2e0dc828a82a70c440a9484d8e1a4972418c31124f503c60e080f081d7070407540e9838203a2077c1c101dd03b60e080ec830f06f40c341af837606ba0d5c1bb0355188e38886228c431c44310461f8e22187a373c70d0dcd1aae38786aa8dff1c2c37f46a98e1e1aa2353c70f0d4d1a9638786a48d471c3c35141a9837606a20d6c1bb03591bf638586fc8df71c2c37d46f98e161be2372c70d0dc91b8638686e08dbf1c3436f476d819a1db2251c3590945208610e87d5872e1f543d3c8750f4d1f6e1cb857f163e1f6a402c17b02cd1f463e883968fbb0e5c3ee87da8f7b03cc0b444718b3e46e4426446b88e21614235447d80be11f23d4c06124151e2613582508f0716ac2d34773888609a23aed1c30f211a2618e851f84a6093a0f7c1ef1e010abe13e801d018907be3b980cd0e1e1c2c2ca858703de18b48dd41ef8b2a161c264877303de1a2428f87730e1e1c2c06686810b0e1664237842b0d0a0b3c2d183b907660ea477181c723c6167c18e883104a2093c42781f10f7a0abc15a844303c209a228fc70b0e1e1a142c3859908de163c28c875d0f060c7428f8f3e8d130334344827d0efe094418e8783859e0ee43d446898d121dce3c187890ee6161c2cc846f0f071e0c0f7c1ef1d811f2e16787a98f4a3b8a3b9c5870b2a131c1d783a105de3cec3a9c7530e1e1c2c3b9475d8eba113c70d478988aa387a3c1c0cd075e0e84177877f84fa0074104471d904225ca2acc33104a114de141824c83df079434481ee81ff0cc4386870b01fd147e28f85590a6d19fe3668f468a6f1c3438585368aef1a3c67443918dd600fa0f7c5950b0e131c0f281c50e1a0ecc1d783a107220bb42bb813904a209ac14180910e6a1e0c05781ef19a233cc3d183670d620cf440d83270eca1f2c44487890cfe3c3c6cd8e450dde0674090467f83ca1cd41d083af05da16542c384c70f061c4438e457792e63cfc2c3858f12e614740f283a1075e0bb42bb867f1e751d5605a800e872316542c384c703ca1c441d783a105da12dc1988755072209ac39a87830e3b1ea4402439183ca12dc19885950b0e131c3aa83a1075e0bb418e88710e3a142c1c88ef30e6a1dfa38ec1e50eaa16542c384c710e21e0c38e487183ca0e841d782ed0b2a161c2638711089a1cd43c18805015e1814677478d838e1e32434d1c30f711a26066870f0e1616542c383af07420bac3444857863a47da42ad24523692086386870b066207f436248058e6a1e0c3e1478d85760732344c4c90d111d463e787508e9f206c3a7477589720f523b8c78d1da91d6e5ce809714191d4e387870b0ea6475c05747538cbe1994674472b8032003a359cba3012e283a329c68f0cd114d65e2809714310f9e388872b07ce172c2e38d2a87cf1c443878d690b9234b21dac84f10d105de4278882819b05dc25880cd0b7e0ecc2db83af076a0f9c122801b080e0faa1f3c535012203342df83a107660a0c1288805019a16ec1d085bf075e0bb41da853501220ecc1418251063a05dc25885b707ce0e447688ef30e6a47da1f3c70f0e16142c1388ec51da23b54375803f1ae2171c62343b58a6a024406685bf07420ecc141825107ce1fbc42a41ff876a161c1d081ae83fb145c4b94177819a16ec2ca8587099605dc29a8091019a16fc1d083b305061c44385850b0eb505de29a8091019a16fc1d083b3050616ec2ca858702ee07f429a8091076616fc1d082830b6e) (ReplayFast.packedGroup 6 0x31641f681fd0b56101c78f82191b7931f60fe85b31d2e11340f78f2f0e221c3c2d585af1e3e3c8c30b87590782101c6de87ed84321fb462b4759819a0fb461e8758857f180c15f447188e21c7a63bcc6f0409305e010820697df47ac4e0d1e1236124ce4998c16909703d404446d78e161c342d186c109f60eec301841f0fe6212c8df467f8e221c3c6a886331a8907f679781fd18ee3cbc33f86170b563caa33fc1fd0d5a011c60e8bef0cfe094c79787110e1a270c4e085fb08621b5c127842d063a13ec35b47b5808e1c4438687b51939259e135824c8cff07f4797867f1e5e07f44b38bef0b563cac30b85fd18ef1b342d78f3698eb05ec079810e97df21243e088290e1e033438585a30d060b3c0fe8f2f1dc61c4438681c7237e0acc35885ab1386185c795496783fa3cbc79d86eb0cff16ac2d7803f008e185c33f485b8ffe2fc49168f4b0c0216a43668f5a83fb07f4385870d0b461b0479f41fd98ea3cbc2d1870d0e16163c2c3885b0a3a1b0c0fe831d12ce07bc5f785b314dd259e38783af07523b8c79d85b30b5616bc1668e9b1e563cdc15d868f12cd2fbe3ff881d17de16ac3ff881d019a3b8c3d282cf1e763b047958f370042081c30b820b17d92fbe2d48ee3019a1e941678f3b1d823cac01082070c2e082c5f7803e90b7216c79f4c759e7e1c3c066870b0b461a0c34084b109f61c342ca85870d86216c18e84c90b0e0e840d582cf07660ebc1d482eb1c9a31dc70f8c7516e531de23082ae98eb062c02f814b25560482639c1c518e348048fe485b8b461c34385885a97eb1d3c05349b587ca003a40bc44308551e060198a52896f12dc0f7477180420fba25bc8171e7e3c6c79784b707e616642c38c0b0f0211b400f87110e1e185c4de83bb019a46fc91187ad10462c642e7826b0416156410288008cf303342d343e78b8621641f344b78cf226d427d85c5007e1c3438587710d8a2fd419884b707763ae23b8c8170cf2172c7938ed50776071432187290ee207b2635c43107252fd6066870d0e16169c362862b0c5a0c741988c6b12e63b4233cc3f303de008406683ed0cf22fd4637c5990b0e09f4236467987e607bc01080cd07de19e42d34c4980323122635c68f0cc21e947774c49844a015242cc0cd07660ebc42c49b587e6220c78d83bb07e626d48e9859f00c21fdc20f844d189121661f6801b10b131260668c6e936b071c771481787e6318401f8c6b0d5e221440b8c490e2226d42cf87f7019a3c6c8e9841f00c21134637ce1f03de31b600f83ec902f163c356881698d71c343888c611382270c1f98f2f0ffe48b444185fa98c3185c7974781819a31843c04c0b819a11346308c0a95b72b6c3004c6985b61f0a022c01b0089319615d8cc698c708440f54c61987a0fb262fc22503bd316e0e98c5385763b9a07fc58f0b0e146407f851a98a348540f54c4f83d63136394883e96bb082c5ae4c4987763c6a623cc3d001d199e3478666988b062c0534c3fa4320f4261ec3b30742007c0108282986f09c40f54c3580be484a619c01b07dd30be128870d0e16163c2c383a907420ccc28d86c098571d8c3ec478198161c44387870b0f0130a639491b48f6b180c65446798cf21ed2613c1c5237d30862138518955b2ab408a8ba0983f0b643d24a4580b22912507c059141d307679d86eb1e7d306e7a786eb1e9530663c891b703d9305e91188230ba5305639181ec8fc310843f087f0982308946014a5f94be0e5a605c50b0e221c3c3858ca70c0632ba601c01904091d663ac850b07cd30066008dc5042236da600c20f04323b12187c30f0d512ff60c3835502192fe62a3834f030d2fde14e862297eb00841044bf388060f2a5f8c61715b617fa5f7c6610b9d1cde39b83d097db1a3c2e74beb87e617aa5f4c0c5017e2f9e14d80f097cb113c2104be19ca2393c1db4bcf8c1219aa5e3c6d50ec62dd25e2c2cf040d2efe16d81ec977b0b8c0f64bbb85ba0aca5dcc31910e12e3e0d580c4970f0d4c14b83b696ff1b24361853f15d92de66f98df1076d2dce73b8e73076d2db616d81e896d7077c10581ea96d312445384b5f8546188a5aec2b503c12d6e16d8ad183da082c5684b598cd22d5e1da87a095a32b440f04b458b722d1251dca3b23612d3e368852b0fb52d2e2a1844a9693122c1f64b45844e081259ac5b30c4e0a9c15181de965f124c1fa4b278042007c8324b1f8d1a194258ac5a107d92c3e010801f20d105fe0bf8200961b105c8034b0ba3c229aa584c6c90d820d443734aed86ae1b9a443c30f0d4d0bd6228888685e30bd41cd82f0910f221c1e84aeb863a47b2574c145014d2b961718ae1842a07b256fc5ab080a0f2256ec3190d4d2b6e91687fe95b31e3c51840df81be021a56bd21915352b56228921907a92b4615a91b089bb10843f984dc959f12443114acd8916188a563c20b157d2b0e374866a957f185c2e84abd8d4e17ba55cc62b0b52169a55ac2dd15012ac60108a8a9557101c1e54aa788020fb254fc5b7080a0fb2518c20f14612a2e2db8a8a9537113c1ea4a998026484a54ac2e323691e2e3c5839695270fcc24d9006952347342124a8f96d2225a3e6c78b0f992a2e20283ee950f126c1e64a858b56401c1e484e70a861672541c4eb0d4d2a0615d91b094f7083c25f4a778dd21b0a539c2b503c5)))) (q (q (ReplayFast.packedGroup 6 0x2be0578f2e83fb0c7412840af9dc607bc066803f03fa118425b801f03fe3b0490183f1038e3cfc388870d0b2a161c1d783a105d6132c0578629240e46d479b87290d9a25f432141fd87660e840ff828304a20c747608e1f1c9a0b640fe41ff83de0ea41d0802103fe156c12841ff83de00840ff800e8723064c5ef41ff84fa07fc79781ef096e0e443148f3701e63cfc3668ee3038e00fc386858f0b0e0ecc1d783a907420ccc5b9851d049e0c84216867f176e128c380c13f16850e4679d8f3f072206660cc8f2a8ddb016490946d7990632143578c808cff1b3438689850f8919e622683d08cab15741b98a268c3703e41e545d9a446208c55f445795fe044c519425595ea0454515403f83de095402380cd0b2a161c1d783a108ae00fc2d3862d09960bbc1f885d901e620022ecc255019a31bc1044599969a2f2c09e8d088a6b2bc45be814316ed00fe01f8f3e89fb037402844d98662093a0bac2c302e912de0238678807f07bc0cc803e88f30714398445784aa003a1c8c61707210f9e10a81ea807f3cac12a803f0fde1ec201fc58f0d5a161c28c8f1b07761c443868f2f0c2e00fc4098d8d183a0c743668f370f961db212ac1ef08f2011c06687110e1e00841f3825507ca0f7c2f384d91d890f9e23c8021003e383c2cc83b3003603bc2c383a1035e011c06687110e1e0ebc1798ed108ae0f941ef85e710b23b1425b83e70e421ccc330853488af11e40108ed1075e0e84179801f1c1e3c6c22b84530ea511e623c819903dd13860e284b905c6040223cc1ef03ca3c6c2cc85950b0e0ecc1d783a10036007c92481af01de091423c83f307b60f7c12a82f309c213f47028dab1c5a0854171850b96c6304c08a8a5c89fb0ebc1d081e504aa0bcc27e872d0a1608546e882e31b5d142e5b78c41012e280a27ec3af07420794179859524920eec38784fd0a1636bc72e82150cc624ca285c2e30232045c6e88215146d13f6388870f08a6339c60785c719d113861d783a103ca09541798587035e1c3c1d983a91c462f847a5875305c602bc3ad865f0d6511e679581e508f209541f284d987660ebc00d82450eb111e61d983af03ca006c122801f1e360e8417984790e6a1cca23cc1c507760ecc1d783a90742388c5f08f4b05c631c220ec2d923610fee07c805086d3089439743058d1e185c4df42558e1e1c2c1d783a105d61a120fec2b30f7246dc8fe41939a3e04f45aa40ff80be311206ad20d0149011e2d980d5008e0ebc1d985dd048e101c0f740d58b5616cc02383b3075e08fc123801903fa168c0f7885918de1fbc617404783fa1c4438785b31e5e03fc1b48617008e10c406a85ef1d3e3c7c0e183bb0b5e3d1c1e3849b0ffe207c629863e81ab3cbc1b480470bee185c0f785b301aa0eec2d58e9f038616bc2038f471b8a004c321879918b5035679783690c2e07f406a404786d23cbc30b81fd008e03562d58f1e808f03fc02383690c0a3cbc30b861b01aa07bc2d981fd0b460334387870d0e161c042cc85870776064c1df8d43192a30ec6ab899508da0f5c05d83050d0235245e6865f09b2155c0d983731d521a5c437887b25621f74378825510b5064e07f804706d2181406a81ef03fa1c44387870d0b32161c2f781931ade31746568d3d08da30f40598053149228820c9c7110e1e17bc07f83691e5e185c2d9870d07f6349c1e185af0ff634c40c9863719810fee79783690c2e16cc74f81c31b3e0eec07f80470c3203540f783cf0e0213841fd8655237e1b5c3f98f4f083e1bb427e880286d303fc06a81ef079e16cc2d180cd0e221c3c386870b1b2635ac62c8305083a197434083d71a721764270869710ee195423c8d530b5e0da223cc47907f510762cc81fd0b0e1c3438880ff01aa35ac23681ef0b6616bc386871118b21c3c6c980470b5610741e0840707ae35dc6c18c7f0cbe3aa410c8dd0883b16ac00f80470b461c3438585d91836003c41586c086d31c4438683bf078616ac2ec8c7f1aed03fe07f81fd1e3503fe2d78f370b663cbc0f780d50b5616bc1b4841d077607f438885990b0e1b3407f8ead038646fc3d68b190a16006c010801f180211b4621450b84d60334388870f040a3b541088c570c6618d4625852f180d03fe2d785ab01fd084e031842481ff1c2c38685a30d8213ec36183bb03fa0ebc1d4833101fe29bc166880b0e221c3c1098e6b18ca399220ec1fd0b460334388870d0e160ebc1d48e9f1e8e1b347a786c306623b9c166897305763b14662802118ed0da62d785ab01aa3cbc2d981fd0b461c3438586170be63a7c78f8f4703860eec3668f4f0d8213ec15fd1cf083d03560f78f2f019a113463e84530b561ed406a8617057e388c1df8c6c81ab1ed42d78c7d0a1611340f78f2f0b6603343f6801f07da0efc1e084071872311c2d187110e1a1c2c360867f083a0da4652827d01aa18cc6ba467f807e1c4433f88351a9930e63888c39083a3154623c82b001d1fb63da85af0b5631f4229844d03de16cc388870f1c16388c71587590782101c3f68daa8f6b31f4285844d03de0334388870d008e1ed43018c3d07da0efc6a9841d1b1a311c415c1fd0b461c34385858f0b0e20ac28d815f0d8531fe386870f0e22364c7a386370326332263ec50b089a07bc2d981fd019a1c443868e9718fa011c3da8603187a) (q (ReplayFast.packedGroup 6 0xfa27ccbf510a1086e00c821b06260c345a681e084df0994127414f932a16cc0a7421b809e09bc624414f932a30ac10d8275103609ec0a78b7d05f3495c0234289990e114c22a91428437053c12841f98a7e1b920a7cc2b1036053c13a827b049230044ca8c2b0446075e16281dc829f053c6158995034f16cc92b414f849a321461589951036098c12f8265008e0d7c1ba832f06f20cb41bd925103ae069c1008203003a00642de80e90c420be445281f908de16042c185670dca061c9248419029d07e64528c2b040616f41008019003a49442c685850b26122437281872492133c0a7c289037207e438482950436228404a890311f6247c47089110b8e0d240a7421b8372256c49388e711ae0d2410d41f992a6025448b41a790362654131825f008e0dd41978379065a0dec0eb8265190a30ac11281d50c1216f40fc8621034e0be440980f1091a0aba17cc1c720e241cc4ba9074834f188461592511036011c1af809101d2229435285810b0a153c2c185670ac21b940c38419051213e404a895b12be252c4a4895712a6254417c8343052a04640d344f991fe245c484891109ae13e2352cc2b24a20244452846b08de1634243851d085918264ca8c2b044a206c131825f008e0dd4928837b06f20994642877f01d21a942c9858314e211bc30488a5915a243461e88a4915b22cc456809f117922ce04a8c3d129d18260e3907120e618244e246a59856206c4ca826304be011c1ba8265044a075419692490d4922860e388cd123625e446d80950226411a352cc2b041200340868bf9021113e614381b9090613e430289cc89f31a9427c8349068623aa352c5390a5623ca27cc7090fb60be4302897e85f30be417e89648513232445688b3114222dc46888cd11860a240da83490b8a053a0ebcc2b132a098c6428c8f03ae075435285a709f21aa431486aa89f3265413282630b1613e4278818702211a962d285bd0d521a942c584f10dca1962647cc2b132a321410185a10b7a078416586a4990b30ac4ca881b0b5a089c2dc8c850bd2320c6468c8f049a31fe12f8c7e991f09245e34c8d849e0944131825f191709ec0234c87a0d6113c8364c85903626546158acb0b5a2f1c1318c7f04a209ec0238c8317ee125443b4c83844e16b418a81e098ff098c2dc82270b5a0924101837503c20c240234bc78b5a2f1a60dc265183531f6245861e98ef16b4638c5b52505306e126824f0ab6306a629c54918a5268614d80b301d9182663889530c122682638c6050c06253a637c38506f60942636c4f509e21eba632c37d250925d630b897498c30e144de4c5d8d8a316e364862b0dcd31562d98c1498a719fc5bb86e4989b31142154c4b8abe02bc27484e70f5d311e0cb85670f5e139c0574c458b66222421683c909de158429d8489015d310e215842f07da0fc415ec55f0579300660080469883185c2ff4c3d8132025c47f4c1b84ca1cbc6058c1b03c530ae0e381c52261307661586d4982b093c12681df03c630541a58c1c987713e49244c398c521aa260dc34b183530be19881669847093c1268c1d86ee306e14c8046982b078c18881de846b0b1411a81e098170994397831103c530064ca8263180229423d8c0210f612f2e1128bca980316cc4ca4bed8fbe207455f4bcd8a8602ba5e5c1df06a607825e3c22703bd2e1e01083f096fb098c1274b7786a2093a5a6c5a1040d2bc6243846c938b185c4e24aef869e093a4dec56d0dfd25d64ba89c50cc226f256cc5b915712b4e128834d04992b2e13a82a304992a162b686fc8fab0ca40be81608437070c0e2803106061f5410d4a6f89320aa431147618316048405392410ec12926375866a857b13a415e4a3788a610923dec3310f7928ce195824e9457110420180ae943b16fc0108a1c944309341ba830b12652876102830b04a20dd44b9c97304a1280e2b781ae8e9710943a580a6932b070c0e3911a930b0de40d74973849a24ce14f834d008d1ae628186b890ef089c2dc85ec90b74a14100485984be093241ac01d102520ae0e081bf00320894027481f838206ec409481b838e3b7a409c27d0179203e0e081bd0111202e10781eb10032b643cd47fb837606fc8e191b707aa07b408b8119146d1fb60e081bb037e2b4c4ed8097149513861dc84e08f97122c3dac29d14e11ec62df83ec8edb125430f456b8ad606a23adc12107aa1d9c3f447598ace02ba3a9c07b00761ce43a0473586f215940ae81aa8e67140c212473187764752396d1b723860f4c33181ec8e43071416c8c148e3b03c4388c29b04991c3e27384ca8afb15d42bd857d0d620d9c5e3470d8632203a385c251049a0d3415082688cff0d6c37245dd842a174c62681ec82e717740b9459d94e21b942ea8ab90dcd165627c86aa8b1f104c2f6458782621054028455b849a0ddc12744b7811a022415080ee876f043c085831324910ece90692a9014e2874090403f807e2e1a1d7c03f15090af601f82bc832f00fc0cb43a1807e308a1b8c03f06e107be01f881a833300fc57740cd807e2b2a057c03f0b39011e1db803f83de06640f7803f015e1c7476080211dc6071c79780cd008e169c3158f370c5a3cec388870f18c21a3c4df922310461c645f685cd04160fcc1028c0b07410ea65f8922304a61c6412683a184d62c620ffc6650c25) (ReplayFast.packedGroup 6 0x200a4c1c1bb037a2c042ae8705038227b40d8882116a20a5424187dd0fb621ec36786989043166c1d886228fa31c140de81c113da06c42cd865d0fa2170c34b887b0fba0a361468295164a2d7c5a847d181b23d640de859b07622082336c6cb037a0e4406c859b076219b43628f590fa220865388f4d1007185c5a847d181b206f40e089ed03762c043c58dd3006600c45a385e516351e2e3c587c7882e07040df80508f17005c717818b1cbd19b636585970b120eb41cf866d0df61a9c31586c68cdb1b2c0dd81bd16020e4406c866d0ce62ccc08986c71cbd03662c4839f0d5a1bf406c4701838206ec4f9829517651b660dd81bd176a04fc5a046d7837606f438045e1837606f40df8a2d027e2902233c13d0a722f7a1c8c1bb037a06fc526813d14690b962cd83b10bc229c206cc591074e1ab437281bb037a01041c88c45167a347c29c8349176215741b981bf1576070450987030b1206c42cd83b10c46346c30282950906180c36b8d0d05ca119c23680910db2200c3eb87db14fa29e406c8125033d1b6626d84e31a2a0f5c68242e58b220e9c35686e5072231142cd83b10c46346c30181c114260a5430286eb03762ec40de8b3d1a3e14e41a4855d06e606fc55d870303620e7c61486310f160a0c0f286d9184a07c4669811305f61f443e382e48db30a5401883030fba208444886170db11e2e0e08a130b360ec43118d1b052a06f459e8349037e2aec0dd8bb11306206c0d8809112be09f43c58c850c2e190c39491b51d860e2c7674c298b220e9c35686e50722311468681c11426166c1d886231a360a540dd8bb1037a2cf468f83490aba0dcc0df8abb13061c0c40d858903623124237809104fa1e2c64286cd0c8630a47654c859e0e3b1c3e181151ca51e2e08982fb0f16067a624c46118921b34712818b1ca53126714818b1cad0e460dd81bd0d6a1ac41c84c45837606f435787018e022eda61ec1c1037a0e9c1d8808904d130ce2218817085a22dc1d083c8985b2df43f483d0985723340574c1f870a0a0c2de86fe981b0a5c1344c018abe13225fcc77702912fd618a86490d552f6615080f097af017c00544ab894e12ac0574b7d838a002a3a5c45304e21d2a5b3c18b02352d362168487085d2d2629e844a9617101c6194ae78776114c8ef4ae384fe09dc0234adb888610a255bc1d30d120ac2530c42718892946031844f153647343994a478b6a1e0a4fcc27f01ba011c4e6c12f009d27161cc832f18de31723e6d1bf064f1eb458c419d86ca0c9c3e6819c934316dc20285ab0bd50b4619882d09127095c449495792ae016402f8ddc92af375402d8e0692a746d415981fd84d607f242bc1c1037a48da25ec1bb037e33bc5eb811315c50bb60dd81bf19ea2f640898ae6857f06ec0df8a47022e2f4204ec5b7247d026e1668110812707040dd809b013a024c4fc40078b1207040dd81bd0b220bb44ab85b512a620d400380c3017e09ac00687830c5a3b7c75e851d1c960b6442b8160800f0afc213844d12a6257c4ab800700123bf42d584bd0791254e4a980591c39254e4a987fa92ff07040dd921692af254c4ab87fb00b238744bf91c7132b03cc739497f857e254c3fd80591c3a257c77e81c1037620d42cb8589075a166c1d881bf048a10644bc8ebd1b7e3ca42648e4b042a30b4530811516cd25e66df83f91e5125d690483d092af254c1d683a707620e7c4ab4965838206fc027495780b62de2176c953057e07040dd87fb00b238744af88351dfa3b7c79c83ad073e3af417682db12ad257e0e081bb12b7007c23080be92af3ce42cb8589038206f41e784c71c9612e450680671661254e15f81c1037a48aa4a7c3f300a1252690a81ce8ff70eb41d383b1073e2de215fcf17057e018470e441f85b2380a15fc2bf075a0e9c1d8839f1e2e01744078b78857f107c78b81c1037602fc226843109f60afa20fc431038206f400084fb003a005c00f894f1292093c128825304d6107c7378eb71b76016c6f7923b1d2a083c62881ce883f0eb40e081bd076201740318e331bba399c6d88e6d2476113c11e8e63083e083c3fd87f092930eb40e081bb037a0ec44a4805d00c638cc6ee8e671b6239b4043923b049208f473180c3041e11343fd87f1083d25260e081bb037a39bc02d8def010e48ec1298249018611344a4495185b23aca4a7c9510b3616442254949875a0ec411e8eb71b763bdc7238e95129e25224a8c01d001a06f40dd81610382021c18e843109f63b7c12480c3089a002415f8eb7183e391a4a7c20f0ff61e4215fc00700120afa4a5c6cd15b5252675b8dbb14623a52493c1290e4a0e5248fc55d06e6067248dc3490da9245e58582b29223126c088490d837606fc5b3811314c124260e081bf181a2a840188a0a861b0c341034903891a268247fc3110612081a47dc26314a123ce206801b07d923ae4fd811313b51346228874c82570c1c272812b156e0362266c4d10b061332473c4e9098d238604a836f033d236e185829903e2091246bc3070d2923462b881ae8a4b110c29248cd89de139c1f748c98b02163423648c38a82147245ec45d08ca22cc057840307dd22de230842a91670f5c62383c90a861eba456c627169229c2452c5bd2505228627586a290270b5c01d46a582f60582304c49117ed14fe103837d0612))) (q (ReplayFast.packedGroup 6 0x19f44378b3b165a29e408c88e0831f04ac0948555027e17842c481bd074e16441d8839f0dfe1bf432e862d02da1b64272818d0a562d0c3738631026e235c33d8c1f0cfa21bc59d8091165a29e408c819e831b04a42f084e5060e07040de813f13d6120c384855503620e9c2c8882510f21a5431881798dce1b1a0b6c589073e1bfc0e081bd027e27ac24182950e1215542f083ad03620e9c2c883b106c60a345968b3b02260bec72984db0c2e2f8434d86e71cae2d3c36b4137837a0e9c2c8852b0a4e2d0c59c83fd0dcd04ae0e081bd025204fc4f585e103760e3c1b98191031a0dbc1b5804116522cb44108363167e1b64241812b006207c4589412982f2166c1d88259037e05e455d81f51a3a13941838291037a2cf40e08a1303762ec41d681b1074e16441d88295090604dc0c986e50dce18ac0c7812906820d140b68cb918ce294c3268025006230940ea815324de091a0c7c1bf1576070450981bb176206f41b98191031a0dbc1b5804102563204669866d004a00c446d8c248253063c24182950fb60e5c0b7825d151a0a2c0c58128831f0a540c74137852a13941838349026e063e0ca818f124d04de1a4853909060a5427283070fb6063409b41f5852205e40df8abb037a2cf40e08a1303762ec406c8597075a06c41d38591064a07d418182fb05fe30946698cb905ca0d8c68d80410906157418f86e70d4e1c340c9865d1a0a14e42718654863f06fc55d81bd167a06ec5d881b10c6219243238d13032614cc26f8c1c852305e42cd83b10e1209663118d1a83eb05e419c832503ea06fc55d81bd167a070450981bb176203642cb83ad03620e9c2c883b1072e2dd41ca825d151a0a443b187a71a0a0c7c612803108ee344c12c86e70d56064c2e185df0a7207ec10f8d1b0392120c2fa80db18ce0194134431f82f20ce419281f50382284c06c82e5063e120c68d433983762ec40de837306d601041b18cd2864b06f40bc8b3d03762ec41d3859106820d2465c864f03250c7e0df8abb037a2cf40e08a1303762ec42cb81b1072e2dd454687630522341438682591a2614cc26f8a2d0fb50a4654684e3058509663188645032614e436a41f58382284c1488295184a0b9468d417981b207040dd81b1037a0e440fa813d067627f40bc85730af615d426f84db09c613945e98bd517862f7412c828d00820c7c19287dd05220a545b8833917b50c962cb81bb06060bfc5b88b950c921c3218fc597075a06ec44e88910de2197435386310c8a1672146c589073e19c437f4259837606f41b08367173e0d8c0204179837607d409e81c113fa0cec1c881b1037a05e45b8803105220c0c12c804110422f6c3848483051a0d845cf836317ba171c5298303052200c40dd81bd074e0ec4032806d0a6a04b4134876f03920d1c192428d86060c7a12cc391060607040dd813d13fa0cec0d8870306ce0c7a0bcc1bb03ea04f40e089fd072203640d881bd074e16441468179071a0bec18382ff173e2f745ca82e517b6120c1b1804104b2197433a8bd50aae1bc444d882508ce193e32386e684b306ec0de813d06c601040e089fd09060cec2cb81b104b2221c2338bdf0d8a18c47af86d5111e1bbc41243638b120e7c33986fe82f307d409e81bb037a05e41b1836106ce2e245cf804103e307c42ccc589073e16620f8c1f10b120eb41d3859107620e7c37286e70cda08fc37f867d1101166637f8a350df905e60fa813d038206ec4fe859b076205e414a862317b505e60fa813d051a07040dd89fd06760e4406c859703621f741ca88910e4a0b0c5e18179172a16645ee870d0c62191c233859d8daa2f7a2ccc1f5027a06ec0bc8b95072207044fe81b1051a0cec1ca872505862f0c19c8bdb0fba202444883a70b22166437386310c9e2f4c29984a482f306c40fa813d051a0cec1ca8725072205e4096459983ea0cec09e80d9037606f42338bdf03f61b5431a85f50c622e5441885348673166c1d885e314e10b0e019812c851b06ec384870717b60b945ee4179837607d409e81c113fa0e441d3859b0b220ec40198bc302f21c243828bdb0b3a2f7a0bcc1f5037604f41c881c113fa00cc5e182b5067606c40de8397058605e42cc828d077a2f4a146c1bd037e24420fac1bd074e16440df828d16aa1b9c0fa86470c8a044218fc0310522297a0fac591074e06f41468b550dca1b9c31581bb16020d941c8859b07622d4c3698a7116a2260c4018339066e0c7c5928b2b0c9a169c0fa8b1b0b8e3b920fac3ad0762075411f81f504a1200e0de81c113da0a5427283070e0e18c42c481b1073e1f7443d8802930706f41468b550b220e9c3e8cc5b0dc91bee31586c88da716441d386e50dce18ac364866d8b120e7c1c586fe851b06ec0de8b0106ca07044f683910b360cf43368b53060e139437d86d30b860a3436586c509ca0c1c382858903620e7c3ee887b0fa11b4e365830709ca1bec3628705037a07044f685890362166c1d8839f14e22d4414a87dd072e21ec54686d30fa31f4434b46d391221b2c36280d913061b4c3478f55146b18b43634983837a0ec42cd8a7116a221ec0e089ed09061394183870503762c040d889830afe28b60c78128930713942c4839f0d9e200e46b87d18cba1bfa37dc1bd037603642c4859b07620e7c7ac87d10df601044c185c314e2) (q (ReplayFast.packedGroup 6 0xbbc12382068cdb10bc5a687588cab006411582068c9f32d45c58115152d19362b281a88c97192c5c981131539192e08c8117147919261c181ae8c8f06fc0de810885370a6c077464584a6022a31cc1d113821e52312c56708dd17c615d85e183a2082c5e291b0845f08bc02a45df86321aaa2edc1c30c861e641078a310aae12fa2cec42f169a4b0a290c1c50a411666286842c8b2b14ec2a1842c8b1f04bc02a457d80c6002a2bdc2e303da2d5c3294575849a09ac0f54573841e28c40f5855784a6259a29cc78f0f6e21ca206c01b081a0fba29ad2a9023d107615d841c8a570cc4364452785b20e3a291c06320ad148632182d909bf1ca43d284db83fa46d2268c78f23c22ada252c24f0943156c199447784ce28ca233c445015d0ff628e8040872f03cc8294395857a10ba17ac06105e90e462d988bc871f071c5f7438d80221d4a1b5c06109a10d9e0e191e6836706cc32a421b844a086a1b1c5b311650d862008a2a8693070c54c434780c2299a0dbc1b7109d0d0e1dc8b7c86830044522433d84f6216a19ccbd90e390c9650e9250863f16ac2c7430784ea2162181c3b90ee9090e00e85f081f716bc07d424184860eac12043018abe1c3a172c0630e650b0e2d68876850b006c142416d86f605b2148c4f117e90a362df8b86851716dc479425d870e234212cc5bf0ee1087e18d8594843b152433f41fb8b660f220fac54d060107c639685d28363081c10482230442322a0cfc48d01d9065629185810a41064e25c83d2831f1eb43cf418d8b4210f41e48175891210aa0b6c6bd0ac61bf20a0c6171ca504de8f981ec825716f42d341298d8e1b1431689bc820308e40ef40d98e321832020c1bb037a059402083ad074e0ec41cf8b72810305d41cb4041837606f40948081028a050c4108b03037e28942c4839f026e050402086ff0cf60e2c33e8aff15ea045c72986171c9d01060a08631026e04ac0de8129010205140e081bb0286279c4108b0309060a5438481bf144a238c06c881b03620e9c2c8804118ba0d9c3728f59160e185c295833d0daa3d3444788910b7216dc41287dd1da63c4426d84e306060bec0804141826e169409581bd025202040a281c10376050c4f388211606120c14a8709037e289406c8597075a0e9c2c886e702822c1c36380410a560cf47ac83670c2e05b47a684e50b6a1a9c5824137825606f40948081028a07040dd814313ce20845818483052a1c240df8a2501b2165c1d683a70b2204dc3738b070a560cf40a080410d8a0d9c7ac86171e9a05b426d84e309ca2bfc57c8b050d4e176c33785a682db06ec0df81bd144a165c0d887d70fb64ac417d83070de22bd4582865d110d05062c883a70dce166209bc12b037a04a40408145038206ec0a189e710422c0c24182950e1206fc51280d9036218c409b8b070a560cf436a888f104a137c26d84e515fa2bfc5828649051a2bcc02082ff0af904de1d385910dca18ac09b864d0b4d04de0de81bf07fa0442095c129010205140de81bb028606fc2c483a70b220e7c2a8855315fe010437f86fd0cee19ec2d386c70dce192c3268110810307040dd859b076204ac4f980810906188c5d940818252178404086d909ca06c40dd81bd02562bdc296818d026e01042a9857f060e05040e089f3120e206c0b641378252178404086d909ca0c1c0c681bb037a04ac57b81410a5a07044f98907103606c409b857f02db05b4013878482db189409641378252020436c81bb037a04ac57b852d0bc215445d784e5037616241d38591073e1bfc37e865d0cf619dc36385a70dce18c432588d709422eb2040c18d037604ac09481bd02da04dc04085510aa62ebc1468040831b06ec09581bd074e166c2c883b10e121c0c3828bb300822edc538866d0dcd04de0dd812b037a2bdc09485e101b2165c1d684df09b6138c5d68baf174e0a3402081370e0206340c786a90d562fd433a8645171a2e5c36b834305fe0db4421418f826e1c040dd8bb3051a05b40e089f3074e16441d8839f037e170c2f28b6500620c0c06d87570f4e08740f286050c062e145d58283017231740278dd2831b06ec0e089f3037a2bdc03783bd175104de2cd83b1026d05b60dd81c113e6166c1d8848309022ecc5d381378bbe29c2040c129037606f40958af70a5a07044f985e10362166c1d888250fb215fc44787ab223a4b143128081176629c417285df16ca2e9c18182c2810304a40dd81bd02562bdc29681c113e6178406c8597075a0e9c2c88615052a04dc31886e70d561a9c36b85c30b6a07ec2f985f5175214d40b68bad01022e3417f82c3077a2e9a040c1bb037a2bdc1a4818d00ca02020c6c3a7076209a42d681d5077a17aa0b6c1bb038227cc0de8af7074e0ec431c8827171a019413481c903aa2d940188303043d04de0dd81bd15ee0e9c2c8891b176e1b9c32284a5175904ae09b8591074e1f440e081bd025204fc4f58821167e120c14a81bb026e0104381812b0aaa178406c81b10dae1b142958f590c2e3d340b686d9060e13943ed88250da221e434c416d838206f44f5878b1ba600cc0188b370bca2c4a09bc1bd025204fc2cd83b1026e188c59f4137825204fc0de818f165204ac0e089eb0aaa17842c483a70b220e7c37f86fd02da197431686d909ca06342958b430dce18c409b88d70cf6) (ReplayFast.packedGroup 6 0x4572024c0490332446a024c75309fe06642d582d522b6004c00a804910b604e4837901d1f4e066441391310a0209ac631879f089e0c9a280c0dd001a476c05e82510ade0de40d544ff90b601240cc82d51dc2004c00a81c31dba062c22880630772167c3d484dd24321d3c27f85010866217c05180a709660a1a16ac85b0092018c0e18858850f0a1c06d82d50afd216e0cc889c8ea7066485842678c2e1d4a024c1990092453a0ccc2670b6642942d98267038e01241dc91250b3e216c3a787f7222a27cc0cc88b291c30cbc128427381e64382133c26704e620c62d590ca84e7099c13982bb038e0ee42d0800d0c860d9c1c787990e520c74167824f04a2094c135878d18c6082c10390a68c6318c412988310f1918c6127824d063a09ac43991f318c509ce4de826784ce149c139884f117a44ea139c27304ce072441384d1109e23843a787f703324232293c5ab233110862c181ae84e7099c024918684cf09cc31883b9038e254c321857d002a167c031834906ce0c7415d838f059e488c8e187990ea210842d0800d049e0944129829704d61e34293820b040e3af483490151f3e099c4fc498381e643aa4a9c2730c620ee41b3831d038e488c8e186430ea20aec1c784210ede0944000826b12a6149e228885f0232029a210c3b90a4d066603185a1001a11440c584210146029c21880c704d609341288ad30412081414f8269061606640444631930609cc45e82bb0c62072402491370092209c34c9081104e170c02483cf08d61dd430b84551989238615d85a1001a1e5c3df88e110e5260e02485ab23091dd6565862084e7270450981c70772190c8df92230ea21ca43f987ad23860bec2d780f31e623cd44c1910700c211443d4885f0872062c172877509fe14042598433014e185c1398a270c15284e02485af231127ae079910289a303cc88243a98e8e1e5a024c5b30092134488d40498b6601242688a130752016c45943a98b660ea243bc18b10ed0ea602484d1142616ac89389eb214a0ea442d89f28753134485280f321c644a40e3818b077211542cf83a90e9e01ac0514a138b66402a4fec2d9214927ce88a882720cd27ae0e3885891b7017c800484f8b5e4682268c4d12162213c46d49bd8b5e433a46bc0f32139213e4de801509a2070c42783b901e6235c84e49bd89a201247f848318f221e548db91e118c61e2e0fe887289a3070c1dc8831002a13444de88db01e643bc02d9213104244c4413878b20dd26f62d5915a906313444de47a78ade06aa268c8db09a222f43d380150576070c1dc88312426016c02c89528f4f070c02483b9202a209c81a8fe508aa1e9a268c8db0576070c02483b913d6005426849eb8b5640ca46dc1c300920ee44f5801513e6484c46d49f3809227ac02d89ed8b5e220246dc1c311b527ae2d79036938316bc2d5919a937b012480e4983a11e209c89e495381e6416c41390ea929311045844927829e216248dc2111292318a0cfc2a5033d244616c89078f461efc4a948f3854629c2470d1b1063a0b3c127820704a6082c3c648db8772167a46bc05b2425234614f8268917b10748f982fa916703cc871489d81e643ba404d20d0145012640b8443085a15842d9804901220f3c404846e9123052c3bd87be80930f3c2218048911f12e416e875a910303cc883487b85b247d243cc3b908aa09c423e485b85b2216a43bc4b9024121be30b8215189e174242dc1c50772137e26f86428f17070c3c5805f10b11e2e0e183b90f1643ba42cc3b90f09213e15d88309097107486948438a2e10ba418c7970f7e2ada404c4431011209e00687aa904b0ee461a482184221e5c3d1881b839e155c6314809891212341e380fd2455200e0a7859e8fb7094c0e642fb84220bea3ecc2090616081217dc2d903d904b61738208823b047409082fb02591f461088abe8f57207c2d0827d0efe090c51081708edf1e643e08ab6809316bc024447f840a08241858246809310ac22680490f5611fc2d5876f233608641fc83d117da46823b7c42b089a004c1dc814f0f1645743b7915a88ff10ac3d585ab029e449c1fc847e8f5710ac22683b9029e3e742d58fc71f4e3f2c7e487a786ce07f43e6478b857613468f584d10ffd1dc613e824c8edf0fe410c876397da0f42396c72d147119f633e85fe8ebb0b7453a4679a38619e23acc0e710961d8a024c00d00920374221842d0856022422d858706e1012622180488e3b20a42fd40498e3a00343f7842d085615843ae875700921d8c057906f20b6423c833850d0eb2424a024c0f501f248ac02483c68eaf12a43ab4763801a039c244805082b70034213815b017d1d7661e86d28eb30c841b34757882a0f1a3a9c60f031e318a399c21104323e7a396c253018e022a23fc3b9089a11fa392c38303551c761dc90788e1f16042c584c88e1b09841274709808e32242cb84c88d3316841a986988e0f05ec0854705887e02bc22c842a85530a8c154808a8e03117c21f408d810e295404646d9883a423a1aac2cd06aa042a36bc3150d551b56237842a8da706f40e080868da320cc31f451f8f1e0c7428f81d28d33003447f82cc86a70d4c1a5824e8d2b1b3435b467f83a6180433ec8290f2519de3ae83d08ceb061404646738fd20f4a233c18304ce021a21fc43f08cd19c61cc83a50746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafe0dd82bf173530d622784531c2930b622883d0985716240dd81bd0b22058c0b083310a3130a61dd8f1682ff0eb41d8817e984b0ee41dd8ef68ee730643cb46ed874e0ec43b9414f829e1bb239bc14f0e6d21e60a7887892a7053c4a944ff829e13fa2cfc14f0b3d2f5e0a78bd69303053c4c04825829e20925b8c14f16e115f60a7857c9297053c4a54785829e1e121b5c14f06d52b9e0a78ae68f9b053c3e64731829e1cc22ecc14f0bb111c60a7847097e3053c5f844dd829e137238bc14f0e2d1c4e0a787128e37053c38d4a6b829e29aa321c14f0c85307e0a791ea8fff053c3ff4c1d829e46fa60dc14f244530660a792128017053c005447d829e11f23a6c14f0e991f160a787c48f53053c3d44c11829e474a340c14f0d01300e10c82151d15283e0a78a0e97eb053c70e87fb141e36fa504ca09013e27d25f7c4fb063a01025f6c4a9095a02ba099c13302192fae18c8bdf853e09125eec407080a09125edc5ab0bd92f562b384ca97a731b43544bcd840e0a641044bcb854a03c25e2c1970b5e0542080c5ad02012f0e8b58bb9a2f6140c87a4bb78b66077a5dac97318052ece132824a8463097c11881de8ceb1b4c057843f0ce92ec6084810d0a8e061a327c64b0c9d2ebe29d8563015d2eb6009820f18a2074231ec2d90c79052e02f814a9757416c840850321252ea68718ba7a25e140c8924b9f94de03025cbc5bd0b7e13325c9c48b17ed06565c98194972b054428e4b938a3a14f421547a7817a1e9c0604b8d803a08025c5c54d030d2e268d887b92386064a18ac62b0cb2194427a83150d512e1e044848d015a12da39bc3f90e6d2d3629d84e70abe02ba0fbcb4d03ee10ba5c2c2bd0882065c2174b7d87960f242738bcc96eb110c1e44557852e155a295c52b108528961658a5a89ff018451241c3838613fa1c8c01f072129e600c8a7895fb122457e48798776190a2cfc3bb0b3d07160e2887896e30ee4909457d877615f254ec3b918591d2e030874a83671c0c0d9480180322a72117c019045d086e1d5821a850316f4140440b8b76102a27ec01709f910362db840c8aaf05a41c1828283d30b64107855705660c74128824f04d6094c40081e896a70c4c1664a2983c628a40ef4a578efe090c0b8812d06ea295a413c2d90ef91e7615388ac838f071c3ce481f85b2209a096c5bd003a09f440f812d16a5209e17d82110f422c148f0882696cb12545af414989f605223d5c01d0f552d6e18e824a8a7f16b429f4a77804229da116c01d0b7208b22abc20f0f721edc8db878f03d2155c5184b55a492162c0c34a41838e29025a9c24304fa0a044b94b51856a043a5a7c239162d22ce00f88b2968f00840074b45889e0f425a1cb1f16491f8e58c87e307a12cfe3948b5a964b470c8db83d1164a07aa116c81f04fa05c4121824d065e08b44994a79979620ac1128c5f04be2cfa2e6c61714f21732522c1c514892b4616c8ad08d6b1ad4305428185d20a041044b4189222cea59fc33d008d2cf62f68b3b854e188a59cce5f18363fda29fc5b90a7d1ade8f081770d6e0ac2531c20b04011ade53186b6825718a40954b378efe090c6328a5690371ca440d452b8a561562599d1b70f1e206a596c06100b2406a595c2a501dd1be62b486f89653094c3bec77d049d2c961058bea94530ad41058a2889b7136c8f64b1f8c2a183a17cc8fb05f12c6e16d91fc8767062c1d944e580c6017c840414b8316052a0dbc4e5036d245e0e38916962744040309060960f0e7c2c883a707fb0ccc1fe4ae780c22b9a582cc19039d19f633e81ce9607094c135891a94f329e42fd481b8422206a580c2d905ba44fa57fc0f32211254e02f818b15fe29aa340c05f0316254c535438187021a0257fd21f02412bf62c68585091e14742144af98a3609240204a9d90562a7234dc6290d36195a1cac95f08c20e5445b4af781e63e02579c2cb105a078412986010d9619641ff86290bca2ee226fc1c509bd2b2e92080a49577011c5718ab7865a092a54ecbcb1822089462f820703c20a5c1be88ff008d14fe5a2822703c214fc0ef4a9991fe00fa533c1c72402299a52aca5520392a5e1bd86fe951b0c844204a85983609943694a798d962c7a53bc81f04fa0c9253ac4530871299e16c838f16ba07b227cc18b09f1298e36582b50cb1297e079910a94ab3b7c60d479d85b21e72529c5bb25051c8e0e182110e4529363c78a38948b484c4884a4185b2298a137c2650efa09ba193c85b04e20c9c3cf4a3d84e22c6248bc2d9122d17c63cc87c10be11b6e36d86c0946b018c1a447238e4630da519c46508ba02ba516c219157d28ae4fc908e944f03cc86d489191220aca2f8c5a1001a17c2512c4530e61288628b842c943b0aec3b749cd801a08ac4e646118dd2184204dc1bf074e06f41d6809a8a57318428b852a9427016c7f149f98b42003445949f38d9629da3acc4870eb11c161f987d08e031c04288850d0e0913e627c8b18937b046415949538ef2052a3bec24d063a1df2380c42f0e0210b2205c4c308160fba07bc0f7009d22ce230895f1885216e16c91fc90b310bc3a9842a85ab168400682d4904f1a2415943818d0e0e045424753884e1ec415e828c8aff0b74524450189860fba27fc257141d0b562ca8c2a809316cc0244199889e1f82024c0490332) (ReplayFast.packedGroup 6 0x380c0308e4685e70eb41d383b1073e20f41798be11c6e1f4472942f38f7e1e8c01681ed2366300c6dc415385e616dc55c8597075a1bbc35382f30b6e0f4c1f7800d081a096401883ad037a0ec41cf85ab0bda49540a985368ddf0bcc2db862d0f050f4e17985b70b561382179c2f30f6200c42c4859b08da0bcc12c86ef059e16fc270802100620f5442b800f1c3a09642588e4b0f6211342df80210ec20f4c4a9899487a70ec400087e307a609ac2d9847e8fc7004c00187b3031616cc73147b3838206ec0df89f5005e27423b0c3ad03760ec46df8f291ce616cc0c582471d32086447e46ef85e609642df84e100420eb40e083b1037e081c2d98051048d13862cb85892506132a1e9cda90ec236c2179c1c1037e0bcc02b84e107a636e46d68db51b8636cc45e80fb1b950f4e27082f30f66392c1798c03075a0e7c17586ef121a3b7c1d6839f05d6300c2cb83a70b360ec41e98ec31d160b7476785bb03361aac76582cd14e20aec60385c518111bbe0e081bf0ddd0f4e0e081bb05b20f4c5b18a01012e303a3d9cc0300620eb40e0839f037e383470182eb1c220b64377c909140200cc52e44e185e600c41d681c1037a166c2c8839f24761bbc0fd8431089616cc1ea81df12ae094c17587b309c2380c7108dd51c22085400882d912561c82270c1bb09c237646fa8ddd1bd608540c582d916c51ece6f484e11c191bbe1d8859b14e207040df80571b8607ec01881c1037e015c6d48db51b5a06f491d83ad0376166c2c8839f08960f546d882eb1b72062c16c8ba116c617245cc44e1838206fc50780c9117222a401b889e85e70eb40e083b1037e21f41224031838206fc018801712fe0bcc27083d900a113860e081bb0062005c05e86ef04d625fc2268835037e2594105805107e63cb427081eb0f461e6c90c881d07a22afc78144e19d661f8c76142f3838200c40df887f09c207040dd8031002e02f4377826b12fe113441a882705e63acc7618ec707721f32179c0310382005c0df81bb106a01441f980bd04d625fc22682f305b21ecc77e44e18062005c0e081bb106a06fc413886b12ca082c02883f31c7e1384757486b8062215e0e081bf10fd209e3778031002e07040dd8835075a0ec44b2823f0f8716cc94146ef8062005c3e343d58662145c02042f39c8632a465287c2806b0aec31c40318062007c1798034866f46dc1dd8c1a85e7165c2c485ab151631c42654067a36e306a01ac1c1037600c400f895f1b7e20d403380351d163adc00983bb0f0a001c03180410662399a01ac1c1037620d46df8031003e257c05e80bf00ce300c1d683b1048a09ac01a833707a63a340098ee505e63a321e9c3ad038206ec1cf81bf05b20bac52e8b63140204540198c1307ae242219bc3ad074e0ec41cf8be11c6e004c179c857123500d61d683a707620e7c01a8e4717c2376471b83bb00ba004409dcc19104100d6601826b02763c746fa83bb006904ee13583ad037606f41cf82f31bc637bc009891b0776094c1758deb09b20b643908ddd16c604ec58842f384d600441798e951236094c4138eda85e7004413581eb0f460eec02e8c1880cf0ec41d6824500cd050602e887480cf07040de923b0b361644809844b0a5e222201ac01100ba327a018cdbf038206ec41a83ad074e166c1d8839f1dfa00c4316803505e638ec033824517c20fe410a8a71028230c2179c0310c5a291c77e8979006218b401a81c1037620d41d6839f05e60bac56042f38b2e16242644067806218b452340358b2e166c5238418806336fc77e81c1037620d42cb8589099e00d43d187bf10d6019c018802d1d5e067616e8ece8063019c35681c1037620d41d6839f05e602440de8031063a094413591b51d5e3b3c25c866b23622e7459886ef066e04f40ce4031875a0e7c179803105663bc2018c1c1037e12e45dd8a0d15523abc01881ec80cf07040dd88351cb638ec03391b504d609445758e3e80cf07040dd8835195100d60e081bb106a36fc90c8ca719560f541e9844d017e003465483b9075a07040dd81bd076206fc4758457005600cc01a8a4b14d208f460c923b000e019c09d8c971bb932ae65484b9189f313c7674ca99cb638ec16d8e3e994f48640e081bb106a0eb41cf82f3194a07040df8a0d155200cc1e94ca598be392a651c43103f50bde10782f703d932861dc8c9f83d632768db8716980732746018ec2993b083c10a8e9c940f07040dd8a069937191c94c810a993338547598589038206ec2cd83b1073e0a0c2378271140d316e62d8eb68ce70ee43394a599832296264bc1bb037a058a64ac5b90f05324e052924303d53246009820f0ee60742647c3ad074e191c2d982cc99174a0c5834c89895e0f32643c19b160d32163a08340990310148034c7980223062583c589160d19ce005867298cf3c8421a8f50958306ec0df8bc11542290c08c8ac097832f0466c811517312f0608b81131781317e25c8f3897a316242cd8469037630d43f68ce502262f42559caaf1552197c55944e19dae1384778402d85b20b8c7784029838206fc0148a01004e2972014c1c1037e00b401489d498b711447064c518d1e177261ac455186a3bda627c2d91de131260dd81bd01e6058a622c3d100161fa2503cc79140e025c5c1463d9e663ca479c8e4b1dbe1a3c31e4b9b8316)) (q (ReplayFast.packedGroup 6 0x5fe72581bb037e12f408c8117149d049e2db8782824b00c44ab4073889e0b92035c07300d6197409286ad160d04961d685b3074e16bc16686470762166c2d58a71074e16442d786e70b2e0eb435585b3059a16840e081bf001a05fc103804f059e049412a8db91d1a3b9477482190c2e301c62c863518ad04961d8859b0b5629c41d385910b5e1b9c2cb83ad0d5616cc72581bd037e3a8c7a88f451b96185c10c8a6d163a316462b8125024e0ab212ace9900520aec4cc863904a61b4c12a82191bea095c7a042559b4a095c6e3417f809200342d585b30b5e00a41d681c1076206fc105824710fe01447848e931dae3c0c78383f3157e17c441f407380d616ac2cb83ad0b5e1aac2d985a30b4216241cf82eb0d061bf40bf803100920bcc168807282ff0eb403585b3074e16bc12a4073875a0e7c1758e4b1dae254464c406b82fe2c1c31681bd038248ac1d6839f00d60bac2cb8589074e166c1d885a70062291c2dd846f050613242178251049a09a435e868500e61aaa0bfc3ad073e01ac17585970b122c1c01892830b76132415f8e1c80d716f4645402980520e7c1d6817f05de16f422b806b101e1acc0798c8b190e0f0c04d417f8052115c03581bd038248ac2c485910d660034369868702fe03cc57c4687838200a40dd806b037a48ac41a8e1d075a0e9c1d8839f037e21fc38482bf986a16242cd846d1c9606fc15f8bd102321a1a359c457075a06f41d381bf19351a1e08a8aa48053115c0de83ad074e06fc0148dbf0d0e003464d40298f66115c1d683b1004a08f435980288f670eb41cf82ea8d671ecc72582d90d651ece22b8e8b002636d2359c4571d1a004c6dc468788ae0eb40e083b1037e013c3e3823e8c9f16ec2654457837a070491d806a80e706f40df864e80d701ac1d683a700e61fec00a80111b661f1c586800d095e0956166864680e70eb41d383b1073e2de403980111b7d01ce0e081bf082e08e402b406b8fc601ac3fd8e4b0b2e16241d681c1037606f41cf81bf04aa0bbc265807284ab16cc72585970b120eb40e081bb037a0e7c0df8457191616f42dd82eb04a9115e00886b30d0d0956264807380e6115c08a825500d22752359c3ad073e0bac4158dbe8d0f06fc0de80f30216004472585970b1207046df887f099201cc34384570d6604541de8aa288af07040de8b3100d22832039ce4b038206ec0de81bf0232115c03488ea80d71f8c03580731b7e1ace0df81c100ae1f0c41586b30c8d01ce0dd81bf0f66009c0158a4280d71f8c3fd85970b36004403583bd00e6106441581bd037e042c088800d12ca1ace0ea85b31c963af43598ede80e707040df887f1b7d01ae0e081bb037a01cc4f3806b15f501ce0e081bb00e601a44fb47e3875a0e9c1d8839f1d3200545bc47c3838206fc00680508ec303cc3e446ef88de10ba359c2d91451051e7258a6b0ef2051a0fec68103fa11f20a3c18b028e2fbc0c58bf90e351a1e0e081bd00e601ac4f4464f859612bc088463d88a6137220fc0f318550f6e3cc864287a700544c042d1875a054c1f981c1074e0ec41cf81bf05a2107c1e983db17c2395c72d8ca90d1e177443f8dac87b70b4404983db0b6613821edc41f005a0eb41cf82eb0b2e1aac0dd81bf07b63b947768ef10d1e14dc5d143db883e00b416883ad073e0bac2cb86ab0b1206ec1ed8b9d174618f432f86ff174918f60de81bb15ea07044f88905247637fc02c806914890f6e20f82d101260eb40de83b1037e0f6c1f8800d0036091480982b50216126c31e43db837e165c1d686ab073e0bac20f802d0a6e062c0e081bd05a248ec0a9844d07b6193c343868f1d0237ec1ea805918ce137479046878fde39e2327c7ef1d0914de557811519e1107e16883ad073e0bac2cb86ab02a607040dd81bf1c763b0c7658eaf07a63b3c16e868f0d662abc5d18ce9022a0f5c67843d381261f0a168c3ad073e0bac0a98031038206ec1d383b1037e0b341688e3b1d963a2c75782bb0c9e0f5c29b8e6703162e444f7809905062e02168c3ad076208fc1d382cd073e0bac2cb86ab0126054c0e081bb05a22f8471f8e571c6e084415d8b6113fe2fec04b8ca917fe0f5c1e942d1873e0b4404984e102a60ec40188283083e093229bc03107620e7c141855885a30eb41d8823f074e0b341cf82eb0b2e1aac04981bb037a06fc32783d305a200b42cb83ad0d5606ec34386ef05763b9429b8e688ddf06ec7538e631d3a1a3c0c58ba28d0f06ec7a28ea31d0214de108818b16c5107e1df8c3c87a718b434342f39c1a380c7108e111c5222f4704409381260ec41cf85bf00620a0c128831d0ab216242dd86ff02a60f741ec85a5074e164417986e70d810bce2c485910a3610ac1de83b1073e0a0c1d682eb037a06fc08882b51c963af470e82f31c6639a4138887a812716ec2cb85b7075a1aa40a983e10b4a168453283b1073e16fc018828304a20c74126815307c20f642dd85b70b4a168435d809285e707040dd802d1736062c503809913e1024e1d683f30762024c1658bdd14b5024e2178597075a1aa41d8839f05060bac0e081bf047e013c2578657056a024c1798ebd07a600b465443d384e2281a179c3ad073e0bac7068da91c22107c01440939852094c75e82f318323b7c1e9802d10f646cc04987b71b5238845268e0887a7) (q (ReplayFast.packedGroup 6 0x1da61d283ab05991d762278c3f0b3d1d4e28b8c2e8e23448415d917681c30384044470988a21372380c275008d1bf6223888a8d2f2ff40854661813200ea2bfc17b170d15c618184b90fca0ed42bf4387870e15c21b6c55306da19843788a8f0d2d1bb62c984eb04b211ba36ac01b0726101c58a46d38ac211b2240c6870dc10bfe24082fe8d7f30342ac434d869a1af619780468c4f0a9c2f186268d67104c803468786b62dda18dc31b187515c62b881aa8d03010c92544e38a86123c05740418926010217fc4e305fe1e021a5c34b06ee011a339c01504ae10d4337c6170cf917fe30b8abf0bfe20a441d437d804216fc1028c1720262edc1be80068cdb210c28b83310251193e1838047065a0d1a323c42b033a10b231ac48d179517c605d825115a60cca2cdc75d1775165e21884dc8b23115c1e545898092169a29fd1b52442048206cc61701b2306a115c2290456011a29bc487081e0f22285c5670792121c23441bb8b560f2422381ba89c30e8c1888bb0899f139c26344bd8b26161400f84c8895700340604007800e2a62234c00716f9115e0038bec83ef001c0fb443f800e19b2211c0071789107e0038bae87fb001c5a643d5800e2e121d8c00717690be600382f8875f001c29f43ad800e2aea1d4c0070ea50e9e00388588743001c51942d5800e0b521cfc0070e010e46003843e86d7001c25541b1800e06c21b1c00718650d860038390868f001c646433b800e2b8a192c00714c10af600382bc8647001c1b142ed800e31fa175c00712e50b860038c2285a3001c49942bf800e312a156c007182909560038c46845f001c62a41ef800e0d820e0c007188506fe0038324837b001c626403f800e00fa0ddc007075d065e0038196833b001c1d0417f800e07ba066c007019902be00380ae808f001c023415b80c2002a0a1c00702a6050c04e4153887a10aa0a3c007003e0fac0a1cb4d085d047607c822e80d72b0c364404181062f62018c0ed07ea1c42003c1bd0382001c9158030805b193c1f6402987520d02003c02d083e392c035800700520ee460c87bf0f460474218802d038206ec0de8143063a01040b0804902b63b7c12782530dda2fd4568882b1d79050e725806b000e00a41dc81431d7a245c76f4143823a392c035800700520ee460c87bf0862050c0928edf17763ce20a1c02d07aa00a400383b91832211c3df8edf1e5a3cf479986cd10e60ac43008e99056a094c94441258b5e04aa08ec06b038206ec08e8835000e00a472583b91dbe291475e411d80d60f3c2c4859b0daa00c204dc66f0995024e2d585b7097901ae0168031037a07049158029075a0e7c0df8efd10fe257c0038dbf1c3a3b7c0498df1019201ac5908021056a0bac45a8a5881273bf472582d91d7a0084035c02d027206f40df8995164214bc0854007805a001c6244031883e00b62c483a70b220e7c1fe8e73006201ac2cb8589005a133c04981bd038248ac0928e1d01363bf4725818b0d5a00a41dc84b9028e1c5c3a6867312a64aa422682e105ba10bc27d8681067606ec0e089fb037e292c01984e31c9604743b4923d0645026e7258e1d031606f40e080932456049403585970b1200b4267802903763c346ff83b9028e317c4a989fb00de03240368bc91b9e2dec376882b189d024e0168029184a024c40784310062026c0a18e1900c61e120a1c09b005a3094035802917ae1fe40a18f251e1a114421c41438052392c0168c250136017c38b92a918321efc0a38bd70ff21fa42c4859b08d201ac2cb84cf02a63bdc211814317763b5a0a9ce4b005207040dd81bf10ee12e40c9830305c623ac1b587ed07e6316c0198dbb0032014204dc02d00d6392c7428e6d1cde381c25c8346812704940168efd00d6392c62f802d184a00a438b91c31e2e217c0188e1c805b0e9c1cf809b00820ccc016840502a500b61d3839f013601041998031037e070443f831d00d60eb417781bd076206742d9923b12ae00b412285bf0042494427083f104d609243e5817f089a078c15a8e1d01260ac477486171dc9024e72583ad074e0ec41cf87b9241a029c0c58b72805b16cc018839f075a0bbc2cd83b103be092453892510126066c27082d102fe38440168254833b0e7c03583ad05de06fc0e0887f0b2e16241d88247055a16fc0ce42ad837e070443f83ad0762091c1cf806b05de165c2c48c17033b0bb426582ac813716242c8809b0a3500b6725802d03390ab615682be81372c1c0498b070b12165c03584cb0136168c35f8457097b10141e4842707d1115e25e85890b2e01ac265895f073e0eb417783b104a2054c14183f300420a34103844d0416115a25ec39f00d60eb41778e4b097a3b7c16e8f3888af001c0148c1908ae20f47108abf1c4912f61d681bb037a0e9c1d8839f12d62414476813d16e5115e00384fb0052392c60c81fd107a39e455f8e7c81372c1c2c4859700d6132c22b83ef0336169c2d983c10135115e006819b191e169a179c3e9249e10aa156c2ad1c950bb66018dc31b6608446da42bf9c9606ec0df850a855b0ab408c811724b10ab672581bb037e29a40898b6e84ab0e7c2c486ff1c960954176860518f509561cf85890dfe06ec12a8b830c0a2e9212ac597075a1aa472581bf022a14dc5598a5d0b8e3d220bfce4b037606fc0bf8aad0979) (ReplayFast.packedGroup 6 0x16cc02490cb22e627ac3d58699037e149c845463183162462268c5b3024616bc34c85ab0eea134415d861712c618c2236caf108da0f1c246865381f221fa318c2bb0fb6048a268c4d1219a0f4c15d812301e616bc2d987ab0d3206fc846852784f6062c93389010fb50e062d185a1001a054c57a845f13e20b5421683c708060f5c44a8371070224cc08843d395f2048e35d83d3042218c409143d3809244d44c190a70246149c35d82bb0eb22a043dc87b710c61e3c56885a107a63e7c4f686528eb3048c29386bb05760b741e9c5ab0b66003489f83d3226e054c57a845f05aa27c439683c704821ccc53443d38b4200341dd806307a62bec80a8f9f080e2c2c20583ed098a1d6422b80af08920f1a1e9c05b07a51cb60a98af508be0b544fc800d080e0f1c22184410062161c05746bb8b5644e40918831083a478439686bb14570eec60f46bb8b561aea4f6c4b116151cb60918831083a1ee48db885b160d048e4e085af024644f217bc0130af9048e4f685af219e149c17d82d90f461e6c3c78a2b0422224c2d7812307e60efc20390371f961cb417b4a2b8b5e01248bb41238eca168400683ef0962048408f818b024616bc81b908f145613f48c48fcb077628d2293d13b109e149c45e90cc962b0aec16d8971000a0e3a57cc5af0b6601243888af90b5e16ac2d9804916421dd434c8b14964316bc02491770fb716840068643071e0d9c3cc82cf063a081c127820b0fb52be602491748cab08245e6865508ee2be258ec76d18fa0fb258ac9631623185c8b94b078b5601248b989f9211528ae2d78049145645da0a4c16b02912b1e138826692a709ac56346ed8776254a351c6ed0d452b1e411800d0f9a0ecc22682cf07da081c1f98ac688cf09ac13a827b0142031c23389cd008d2c0e1298a6a95f7281c1a4879690371e6440d4af984f6011a1e9c25707a5296600680dd14b20de405e41b185ce06c257ac5a1001a0fb42d0800d07e210bc15e842a8bdb043408880f3094504162d98105058a492c1e545e78bda2d042f34af3885e0abc39a817095d7085461b4ae9967a179a571c3ab074609a42524ad18576281a0f8c3f9042a208c0f840d794fa035a561c43d10710dfe1bf81aa8f6703cc0bd87b302c616142b784b7077a0fa2503c2191403004c0e847b381e61eca4b2c3b918891cde1dc873681db164c076482b80c620aa376c4f50dd9202600888088b3b00742ce48b584c622d23f6c5b10fd9051e230814691d70ee463c469b880e2592099c2c50265042607981088b53281c475455d8aba280229bc5ab0a6d0d462d4869a83f30d440fc48eb8a7a23aa271c4ef09c5102e00d840a958316c457942f9860e0be255dc49700962caa551c00d10e927a600680c5017e27a45518be6956713241fe4aaf81e610bc2b2864d0e6a06ac13f825093d300344f48be8955b095c5184aa9848e0904185925093b31b9c4ec4aa5898602ba551c49307912a5e86882db216127661c283770d8506b62b2837902ba06b230ec569152d0a4e149861c93a71b1c2b186c293a31444217483798de1bfa14ac295106d20e629e855f015d027e41c89d913a2027c4e948958ac2143422c80ae8ed70aec12b8873002a225215fc417161a2d3c11c876a84ab06f421e8441057e09542174a91889e2a4454d42e785d20b9c0234a9988a62ba44864a8f801a21f41f743b380be0eca536c49116bd29ae1dd843517e129a630b83f30eda24c42ec4a658ffe185c9144a61879a0f24244845694bb0fe461f89f494b713c43594a59802e03743d34a4f80822f2c24b83c8949b00842df8204949716cc533408782f6021a521c5b7080a16ac2f384f1190128de22f845908ae1f1c519c1ef0799286e12786c50a92286a514d1b7186d1c961f98ca2845302fc39280c081db006420a8587026203b41148054941b095c21a8340940f160c2c58c208d7744dc8c290c3117a453a0fcc6bb03f128061b986f0899316142c984c893ff10f405749fb8a22115a43dc81716ea4724244887a93ef09c43e649f58772200a0a9c45902a5195e165882d144a2fac32b410982f604224f8c441087a117c0f785bb0a0202ba4f7c5a10b4a195a4f4c489092e02fa4f3c45b085526661f78bd507d9265601088758b5621d24bfc43d08ad25e62bf842a92e7082c809496b8092003a17bc01305ed259600d8b0b0a160fb24afc5a10f8d21ae246886a8ecf1d9c4364281803a0a024abc2dd17111676010859c92a7114c3e64951a4321fdc17a4933824a291c10f490d80c228da404c0590192202438b4909971a06ba475c561090e02ba45ac25f18de011a44fc4f50d4d225e14c83ab073a0baa43ec56708d10a2e2d5840d161a0e4c14584e70a86159c29b80ae900316cc400487b86d60ef4288842c823b105c586811d0e5521d65458a9f080a142a434c30310d22eea438c5d710e121ae059829a90b31234057485782a202ba415c5031821198633081ea904f404c02a81050f5d203e2df8c168ff70b6c57047ed859620b4314821d0cb11f9618b82448c9f495c47d864e8cef0fe433b8a388fc7136458185588f97203444b47c787920f2c243845686471ec412c848706451f0e2d990e286ab0d54086416782c626140b347b382f620148e8898502c51c0612987008f030b6c6284701849e093419683290e01)))) (q (q (ReplayFast.packedGroup 6 0x3f1c06485208abf219c30b868f23410e560a9801f011e11844598395028e157c28b88170b422aac07844cf898e199c382815310c2187c4df84cf015e159c2b489a50c06272a267c4c702a6199c38288610c3e26fc44a8867096213a427384ed0f061ebc4c688dd099e0d8c55580eb119e00cc7e486171f8d133e42790cb224e422c0078021003644e47e3820f099d213e30b85c9109e43342bd8b47227522562628aa490cf468c30b919c90c316dc20285ab15d11c160a984eb087f02bc2af843e8a43230431b863311622bb446944cf986e0b8c5ac44c787720eec8b584c704aa4482263c3b9077645ac26383d510c21c14266862d0a422c242678ab318020124513470587760ee48b5866788821662267c3bb077245ac2af86670f22208c8ba886709ce133c561862d148e22941e491730e0a44d2433c3cd057a0f2a208c411015d21861dd83b910c245aa333c3bb077245ac3338861902e110c21685990cf7065c55983c68ccf07241dc83d522ea001481182570f16074a263c3d507760ee425886e90ad219ec8b59175099e45dc8bc84c711ce1ebc2759121079616ac8b9868f0cce2634432886110521e3c1e384310886408c12b886711251e0e02483ca8cf719ec94185b30f060f543c5c3b90e2245123c1c67b2506012431686e907aa0ee4002914522ea45dc3c185b322e6448430b878b15a207447d882110e5644d23c5c7910f2a1c648f0878b0c1920de1dd83b922d51a1e34386e6870b0e1412843d58b5e0f5431585a70cf615a441b46db981a0942211c5af10f50f561dd83b9112a45ac07d83d501f622541dd83b922d610ac315819708461b6a078c22901e22f9c1ce8b8e93ff001412b82110cf923be2db8ab891cb11044ff489583360f7407d476788562254216407180e201b4037893e80e323bc03888e4878b0eec8158fbb019242020bac1750789047e08f87670cd1289e2768696943327d422a8c3e93f317b40f1477380261dca4f6c40701f51e760c184a08bc7178c3ce49eb907210ba335c2e3177a2d5c3354953842a1742110c2210446011a4a4c31b02191afe20785ab07910d2e1ac80850d7e128a188c311062e044213fc59509de02ba01fc27704fe00fc1a5824e9267018c0308fde9203011c19d801701c7038c3d348818dd60362435c3bb00c23062431c049001d0d761ae883183ea28845c547db903621e2104c207041209ec11547d980921f223e1c27110b61ede92180fe8eeb1e5c3d185728ee71dcc51847598092471a264c0490e5500b62c98585005a1322396c083165d0d6e1ad8c0c8d47124c0754699902e116c1e9413b873a04ea339c24d0083010406145398a722b422bfc57f0fdd19c6128842f063a13ec0a5456b9f3a419c30b900b01d6004406488cb0f0914865108517129114062df869a89b7113c18144d180920d8a236c2db120d0f4e02491c916ea205c1d9c59509de0b5623180ae84e70b6c26d412395e605c4226831d10d103d651b81c0809301242d980f5214901262d9804901ea446a024c049024616cc07a912083530b6416e91168247048c07a85af0b5616cc2d0800d163a09cc1d9861707a627e457a845f08da03cc0d482d50f86419c896818b0d1e1a8c5f1446d81ea16bc2d9912a87a70ecc09182730b4203d42d9912501e60eec60d87c30f5606fc4a99066876703d42d585b3224d0b5600685a101fa054c57a89f105a90e5e1038209041609ac1e942738766048c07a85ab0b6611b413989f915ea0e5c22684d1064e449a268c0f50b66289a236c0f50b660eec2908a26872f03d42d9839684e703d42d98272876703d42d983b30012018c02f846d13f2148483243b38766062c07a85b309a10ece07a85b307661346268846d13f2419a268c0f50b660eec290911488db03d42d99124876703d42d983b30f46216c88a43b381ea16cc2d0800d0eca0ecc226845307e22bd4258911305b204821d9c74f01ea16cc05382712229048e07a85b3225103d607a8049024645121c0c443078d04ee15287a681fb100c28040f5824616ac8ad838113f203f400685a1024644c48ae914f07520844339901d113a018c09d80131f4e101c06e83ed09fa161c07a83a1089202221c0c123070241ba0d4c56b035215bc1f8438181fa048c2d5913122b645741388267089a114c57a914e81fb134409c81bf04d61eac09185ab0b42003407e83f3077e100420182d522ba0ea41c082cf040e082c2ec915a87530eec8a74381824641bc85885a1001a0ecc60d430d862e0c3216ac7ab08da06fc13d82750b6616bc34c85ab0b42003457a8381085a19c444a8371008e12dc57140fd8f5611b42688139037e09ec13a85b30b5e1a642d585a30b42003412c83ed0ace03f40a9838105aa19c44cc8c61078e011c2c5844307522c2457140fd837e1eac23685a1001a0fb443582590ace2bc41e380fd0112048c2d5915b22ba40748a7825714d51aee8b18503229d149e1dd83490b3d056e0ad887889a303cc09190ee87a71f3450c85d8824716bc268888102460f4a27cc2090fb211fc1ce82ee824713442d791a1024606fc13587ab0a4e13442d784f923121bb484744f9824606fc13587ab0b5e149c2688af5089a1f3400490cf09f2423a293c4d1138111b639685a1001a101c58583ed0ace11b2268c4d10576048c07985af0b56) (ReplayFast.packedGroup 6 0x23da18fc3bb03162454489890f0aa21354282849f100e205215ec88712090a662af89c2835f1b3449041978dd6166a093c43d088200cc0cb82bd085d047e01982bd023e11040cb842e823f20dc01983bd077e2aac27483f3000e049c1dd811f098a225447285491f7646148c69187037624dc0d786cd231106ee10c8215224a0df489b411f80660f5c15e842f023e00cc21883bb230a0a641c08b350985047e1dd8443230a187c14c4033800e0eec18f84e70786150c43e803307c6110c41b87b1112a461489b918b21860b8c30f84cf061e25dc4b685c9125500ce18f854309ce02bc2b483c310fa0ff42188007024e12c41f287b1051616dc4d0889517b61854537868d02860eec8c69187226e3eec8c590c305c6047c334803303762194357871c87cb0eec1dc83e3088645aa1f1c31f0a860f0c43e83fd085e112a18fd00707c60c7c3d7843107ca1ec427584c3877644948c39185226e130c81544eb863e0f943d883e30f5e0eec2588449079622542d085af07da006c8929185226e462c8c490c30e6615ea1f2c83707c7401c2208443063e1ebc21889eb000e0ee427583e322ea172c89043e389da13ac00381270f62225414286f90c3e133c8cf8fc7224e467489c86eb041e24e218fc7830f5e001c1dc85670b8e2394275831f22420f8c1f28861163a133c893431f8ace239427585cf088610c4003831f136a172e1dc8005204645cc12b84cf0c2a23cc33e893d0b96250a18fc4eb000e049c1dc831f0bde0f8c2da8a6d22f6408c8bc86f904ae1bac4a345cf800e0ee48ba83e307ca218458e84cf2331171e07d83bb077245ac1f19187024e46343d791250ace1e0c00391890d9a171c05786df09d60c7c49b898f1392172c8c245c788620eec002854b089240ac12b8b510cfd0bae175824d15a60e74134455f939e180c4d34033918e00cc4c441bb837626422a6c5f31281001e04c800704aa054c59d854d0abe10ac21783a710720ff45218aab0481157e0038099146e1536003809904aa168402485ab136a07041d3801b04811336268800f07ca205a095c18b0192229a003c09904aa0ee485b84cd22ea02641059121000e451424090230ed604ac8bb838b22e512063878443102e19ec216412b8772224c3b5879122ee46dc2d7812b05f644d2003c3b9224213348ba812722f6082c002831d049e0944129826b039e1e448db81eb226a2e5c0f9812504f645dc24080070d9a1e2c4b44545a04645d4105912111261e448db81eb04d6093456988d08a7f1f641c944bd897a232a290d1a30dd64692265c4d1001d131e49188f9027e26ea261c61713fd12f603788f488e7180c48c4469959a2b3c21542d185a20b821efc9cf0be6266a1eec6cd0757237c019898e87471b3406488d2837700cc46a40998416049c1dd83b9096246348b580990376462c37588750042430c335913686d72a8c8e841bb87760ee48b58099080a049c26281bb07760ee48b58405051616ac8c3918d01f621d41e491891902007c2a186a30d9a0f1436f88d281330eec8c28099077245ac1b583df07ba178c14cc3bb2316461c093829923190dae1dd8099231646148c38127231a03ec8c488a10d9a1a3c4e486df0a8a0e8a14cc6f90c2e1bac4e3409987760ee48b5809913da0eec04c918504163eec07d85af07760ee48b584c5024e0fcc200836b112a0f340d7c6290a92194432c868d056a174c41f8799140e1fb489241138c2e232a04cc3bb077245ac26285bb230e049c8c691890d9a044c0d7802107ca006c00f824521020e9414c82a50dc225744698099134d06be09383bb077245ac2dd84c50986177c0899187231a46243669185163a185c4df89c30dbe1b842c68357035e258a1d1c549078d06be1dd83b922d622548c38127231a1b3415a8637035e0e8c2e289c30a8a26aa1d1c98f0a8a261a0d7c3bb077245ac44a84c5080e492c22b81110a9a26b2089c3bb230e46348c486cd218646141dc916b07360eac1d1830b062e1b844be88df022624840d7801f115a1ff21c0ca710f6a0a9c5264127898e049c01085bf07021004553848707ab218c1e4438187760e042349185230e185c2638127004216fc58e83d5231212f426284c3112a11cc2d99125229e0aec4b188ff0dae115c16689bf13561b7431989c288e712f4452812688d3131c4ca8127824e0eec1c09137230e131c25e84c508e6006c1ef8fbb08d216ac2d991850c3e090430b8215126112f626383d5097a16dc2d58861080a2a0c1d583190c4617aa25ec3bb0702462c8c383d523124614450861f060911ce26381b38b7618b443185a6824f0eec1c09137098e16342c98401024e09c4840801f074200b2093c3bb0702131c26590c30c5a16ec32e8473230e0f548c486ad0962148400d84bd1f76420409391850c2e2bac10a879b0f3e207491687ad0b9e183434686910dd21a0c167853f031606cc87f86cf0bfa17ec12984370dfa40aa093c127098d1486263838108020eec8c3802d089a121c0fd912504ce21d48c244cb8b26161426544cf899e26fc4c685c91269133e267892d0b8a24c2267c5cb0b8e262a21fc6c70c3a1b021c0c667098e054c21f84c70cce0e542678153112a0f54382886109d2139c27687830f920e0430f80eb0a42157c4c588d9119600cc7e6868f1f9514868cd908b2066)) (q (ReplayFast.packedGroup 6 0x1fc0938443087a01ec04e861f01620ef41f483eb0b76006c00f842f01d612a4472841f0aca144408c8097138e041408a409790ce032c04b89a90dd6148430b919e812f180c04b8922823322fc465860311a90346047856501a104164d18919012e232a068c9e923a1031e10e86e506ae4a22058c07b024e01fc06384070162160c2a7843d013a187c221842f0ac615942888c530672256c0688299020a19742dd82f30c52046484690930d9a423a08cc119026204ac45f41318e060ee40dc813113462674241853109aa48c2082c105022904c604b8472823323144cf80971225041608c81051345046608c812b8c06232a08cc097020a246208ad0930dd64242082c8670c06267c332865f12de0c3c4d240d19352271c49188d5012e032e84686172115031e3e983e8816323940f783e90b422fca03ec4f70d2d01ee22183b922ea408c0cf80b1088610f403d85170a262394079845710ba01f40ab817d049e094460685b30f5e04cc32784150676008a03ec10f02160d4c189813109ee041407d82cc80f710c403f843d077245d422180cb016201f48bd851111ca110422b86b322e6310422b83b921ea408c0048005108e21243a3879900f6031c0688697001a2abc85b8587045204aa068c3b90d6645cc09884f71f621ebc51c912080fb0ee487a84fb204645d42188009000a1ab40ca8c530b06045430086cd22ee16bc06887950e8a01f40b584af01f62b048908ae303a60ad432c83ff022218a418d84170d5103462d7832107724784068411586420ee442488450f8205dc34a91770b5e034625786b7216e18a45dd917881970ee48a240b1885e01fe093843107721134213817900fe15bc231844320f202c487a80f302d2058c18e87bd02d60ee477f90231df645d48bd81f501a244842d98115056a041c16583cb22ee45141f986cd056226e44d989ad0f762c8c30c80cb090904562d983b92046002400292892026094c105807d0c9e1d04514913481a303cc00483b9000a095c03e87430e8e1e4c42381d31882180415a91730d9a45dc07d84af07fe105c4a440b1888601fc2c081390162128c5778186816305e41dc807f08c6109c83c9175088615bc2c08487089a10c4058917b01a2045485b84af03161b7c0d79176822b0ee48ba8b0d22e631f430b8631216d03461dc907920463ec407581190192228a058c42700fe15b42b784c708c605e41dc90790d5a110c03f856f0ada160c2a78179084e049c068811511c623c40c58191016104561dd83b9022a2454489852d0a0a205440684bb09ae135448583bd121d04560c58191027e02c44d740d181a20454489813f135d0456068865d0772197c3328115216e062c15e891c82330ee48118fb101d60e8c064813f118d045635683b9095e408c0b7831f216d034632e88f107021994476830f110e2ae42eb80fa81630ee426087cb0de101fe0bc8427090e049c21883b9088623948ba9023022a096c8b9807f0162448424f8fb1082a034400b83dd001e13cc3c140d182f2121c23740b189a616cc63683ab077245cc8118eff1df645d47d8846f017602c405b8c7d060a003c30b89b71362271c46585530cbe03448bc84bb0d0a48bc1bf87d7029a14b447a407f82f2049c2438427088623941dc825b22e60454811917509a610c41dd81191f62127c8908c6d08de024463e8617136e26c44e38919137e154c1b9865f09761fac40887cf138601fc44d891f0de204fc35681f511e9127e0028257043219ba08cc179024e110c47283b904b645cc20a849f0e5644d485b81190b661f1a08cc3b9204645d400291210a8a095c1c38b0511fa0464497449f80921f1a12dc25b11c90f7605880b700a10e8e00483b9000a032405187490e7e01ec0cfc25304ae08bc890411591ca096c0bc8487084e110c47283b9022a408c8ba8431000a45cc30f83a3033e448412ec2570cdd067e0bc88e5077245cc12e819f075710543e3419f890e187c0bc8127077245cc0cf90b70dd245d42268fb1075644d430b89b11232182c08c88530e522b821d5c1790772121c221811522e609740cf90b7151204ac32790f487470ee41058387224231b400784cf082a3ec410a859d22690e1e1dc838684bb05e422181150772408c8ba84310b66448412e83878422086489a872b1f61097612b80050cdd096e2d584130f8d067e12e825b022b05e4093848711ca12a402483b922ea1acc1e5917309ee42dc07983870c3e185c08a88d882570ee47d8902301d604ac83c41159362045448c417988be049c0bc81ef04b105e622f88e50b1605e4356846108be121c226844303de0dec63e819f01d60f8c3d78c6d09e6129c36f83a307ca0eac847908d07ba3de21d5c32701920eac81a86cd206d0c9e7e48f9f1f0a0c9c7d343e5919622e42e288ce8747422c8cc90331f8e0e8c8cd419f8f921e0c2798285033e21fa1bdca5b10c105e6230845f090e049c22181ef04b205e41bd87af0f92401c1f1c44d001231f41f1908b206644e47e3912704e203241078c9287c703ac12083e31f92423489d90350192085445443e3801215ac30b873312610dee22f897e860b272c4ac8605137d05e6093842708be07bc4728441001a2a8c3c189f107de31f427884a70b4a0c1458486ff07320dec0bc4305a34a467c8d5830523510e0647888f90cbe) (q (ReplayFast.packedGroup 6 0x1bc47483590d7e45d45af89550be620c44ae413397b21234215409381d60ee48ba80eb077201fc811806d0012024c4aa80332242095c49d88f3091610aa049c00900da25342f9809312b901fe40b813301d60ee403f917500da122c29b8b1112a904ce07583b900fe45d40368009102e06f42268489172614dc89080cd22e6099c00783870c2e44d40f98930817316bc25391c880ff002421683b901d601b4004813f02660f248ba85ab102e45cc30f856108de02e403f413f81d6002409f807902ad04ce0758133029a055e2378816829b002409fc561085504ce1dc80eb0012007400b91351f6204cc231842a82670fcc1dc80eb00da45d443791730b56104c42b41319f3e3f1c1088f9c82570e9414141278012049c09585f50bf2264a095c009132e17dc4e1411f86420ac204ac00912c2258c2f9868712d101d622d82d480db01d400483bb077245ac03681bd025501b6036807507720eec8b5811f22ea09ac0049079085609442b0816d035a11bc24680950c0a0f7a095c0750772448413580050256007400b91351f6242dc107824d04a62c1416c9144825701d41dd83b922d600244f3806d04d601e4128870b0e6a02f2093c009128a153449f406d80ea0ee41dd806d22d5047e03a83bb077245ac1358009012503be0fd888910020ebc2778418812710b40fc825080f30f4c0074075801204ac03a810500f222dc04982a102a603ba03cc00900f210aa082c6d500f601e622f812680eb041403a89a10776047c8c28407050a27b403c412b80ea011408f80eb801203ac22c845f146e115c0248c05078d049e22c83d708ae0f1a08fc10500ea26841dd8115230a3eec08cc1bb126104561dd91850c2e461a049c009116e026400488b700ea2edc08289a104d629342d085a305e6054c22f8457078e100c33a83e280eb09ac0df809280e301c445d88a300ea22aa04ac1051196025448c40938776045400f8119000e002403d81bd085a024c12041158012001c03d8a8b048206f4004800700f62a2c12081fb080216cc08a82a51796302c5ee4115801e09ac1dd81150956046689b827121010456004800700f62a2c12083bb226e09c400481fb07b20eec08a8361210104560048889020a0eec2a39185230e48ec30b902b097a264a082c009022a0464003862703f6041403d8126820b002408c862703f6045413583bb07720414899827120ee047c24584990182005c093c3c90b56090208fcb3b0231041600481050233002408c83c90b561884151896682330464202876c8233002424a81150eda2d9431180cf176e0aa41dc913522ea408c7d8912104ae083c492411584d6002408a8007149a046424a811f0eda0ff42ea8205003a20dc3128428823309ac08a8007149a00240938836822b046413581150012049c09582050b721db2095c0090232049c08f83c1003a191a093c3c90b5631f42154119822a046208fc3cd0b561db208cc3bb077209ac526916a822b0eec1dc862704b245ac0048105854e2b3421540eb801210aa066c0490791026632383c8812f100c1c9801b078e1684466407b872616845854079843e133a036c009085900ee04c8259048100ce59a81fa80130eec1dc807b00da45ac840803300762ac489b8271077601ec1dc916b006600ec5589137013a113400492410e9e1e7c42881eb0c1e082c30a89a0801301ec1dd83b922d600ec0198c81020a027403686d30b6e430c226840d2102002405280ff078a1ecc87f403b80660eec03d806d21020ee48b5803b161616fc2dd9137231609c403c8a95218501e603d83bb077245ac019803b080e025c585806d0b7e44dc8408271089a46143cf87ad1632461a01dc07b0776461401d8449230e01e407580cd0482044e2d98a84819b082c01983bb00f601b484083b922d6096414683f3019a2aec226856f157e185c41d88cb12321eb404a8b1881d701ec1dd91871f760ee48b581bb0c2e24c203cc1050c3d00ee1dd807b1f76461403686a3078a01e401d82a716d101e603d83bb077203ac8b5403b80da1a8c019807b078a231408983bd118213541df83f311960eec8158fbb230a420478c8f15077245ac2188009000a082c01d838d0e761cf41478743248220f403c85d30a660d1408a828d089a067405180a5118e15541b7813f0a0e206440a87dd100e1a4c24e4115841601ec1dd83f31f7601b41e2800500761cf43d18009086240ac1c682530aea44da089c06d0d4601ec1e288cb0776461401983b922d6096445c83e50b9222a412083190b661ebc1228291053e078a082c03300f60eec1dc916b00da121c223848f0922124c04e8097230e46141e28112806701ec1dd83b922d601b40038033088e124424989a1008a46147dd83c501d706ec45440cba2b21b348a94033823e1014019406d877601ec03683b922d6032c2438033003e0fbc232895e80db01ec1dd80cb077245ac24384310806101c20283a11f764614224854b230e187c815861711ea01b410581ba80db185c1f98a690bfe18d403688ca819701ec1d4807b07760ee48b5801f00f60eec1dc916b153e461486180cb07e6123c1df83bd080e047c7dd828d07e244dc2d285bb05b2462c57085dd0f021e84346918923c228ea065c07b07760ee48b58a9f07d600b408f40b189260a6a04bc01b07d501fe30b895480f7) (ReplayFast.packedGroup 6 0xd247c9448f975213fc8294449a1fe1124214447d9f222ee482c801315cd11e6030847c88cb235c0074449932a06ba214d109023243d204bc40716161ec44cc856715e2025a1e2c02104861eac13e869b0851046618291c3089e0c0c84e4037835e00dc45280490c5a291c096811921c6066c87f8449093a006487f84790576119403083c52205119682e840d1ee51126876905721e20c148e18c2d0e560fe47c740378232438c0cd81af21fe43bc2478a5708ca00642249107006e0aec03083c5878a3e4a232d0ef0336441c15d910908ca04cc00a8013059e0b747f586550929123e116848e806f418c8229059006e3dca247c5ab091d127e3448380891f416c036895121e911e658984788893443c22490f6823306bc2478118893b218c452441f8042107a08cd0e3033643bc88491070232427224cc2dd0265125657b800e891f22940248b46883f107c1cb448b8b5e12bc07d83cd07e610c43f04487869227d2242c2dd0579120e56a89f488fb004c152447980da0d247cb4473802a0a92238c2bb08cb0c7c19191e10f32178222dc2cf05791126886909f21e200dc7ca4429827611fa1f2c3e513e90ff61fe84da884f0fcc212c4310b99107e1678132835f06bc8754411802a053a160c5af058106be0d790e3220643bc108816b05b24272206c40115a1087e10f830488031e6419143fda3860c121f8d107117a42721f7c27100750fb6227876287c710943f98334835f06bc87190ef07160f8a1f4c2d902d50f9e1078a0087c70f8c88343e580c22dc21f1c31f23c2107484e43df85e61e8a1eec21100750e3e1828b33063500161c7868900090f6e182831b236e1e3c2b987c91f290016002877287b3001444043d7800a27da1e9c00514f50e5e002839680cf001403343c5800a2bea0adc00502b50f060028a64877f001452543bb800a1f121dcc00510110eae0028c7281b3001406c41fd800a07f20a7c005029d0ea60028a44838f00140e343a3800a29021d0c00509bd0e3e0028916871b001439141c3800a070a1c3c0050ebd0e06002898086e700144a5436f800a1f321b3c0050e410d8600285d886bb00142384359800a309a1abc00517e10d26002834886a3001438b4345800a1c4a19ac0050e350c8e0028642863f001460f431b800a1ffa187c00518390c160028c1a85e7001460c400b800a002a16ac005141d0b36002847c857b00143d242a9800a47e2153c23b009d0a96002878485471c645a141afa1d606bc88441f9895e0cd20ddc3f301f501fe3ef807f0fd101c63cc8070835f438c0dd8005035e441c0fc90ee835f43bc0d781791f250a768e3905a82ef0b6c0bb40d39342034c5218adc8537006c14ccb0b080e0fb4431850a85230014648428f800a176a142c7c91f1509de002836684cf1e1c3cf425ba0b2471c7c8421fa3862a6a102c00503f30aec16d838e83eb1f247cc41bba20643bc16d821102d506e63e48f8e835f083c0d6c2db02d505be0b79288833f0c8c0fd4199859620b407d924b02dd065635885fc8323033c20b85b514da17aa026c2cb105a03ec026816e830f00144a586cd08622a1c31f417d8b6618a416584af06a2195a0bcc41701f505de10a816a82df12bc2f6888882db00141ed8aac82d7001423c4157800a083c23c414d85b62ca4582403780260aec16e84b9156a255c31c87b9006e14d209fc2bb026700141c74127800a32748fe4119800a0aec16e838e822b001453340eb906618ea04ac5110a1a024c3c1800e81271054208407b88620fcc0cc406f87e6064a036c0051005011616d82d9219100ee00284be8067140c877400987f225d41f34007800a2fc439285d8800b00cc02280070c4e2aec0024007801201bc1dd83b922d6001c56f807b03f600ea002c06f077600241dc916b008a001c56f918500f63eec019806d01260f14045800504a6099489b9125230e0a3451c844d0f221c6458c409380de0eec00483b922d62b7c08a88ca808b0eec03780451f760ee48b5800915be01bc1dd8093077245ac03691850c4206ec14e8928812701bc1dd83b922d626848c2811502310116019806f07760ee48b580090daa01ec04b80451192159c42c400580de01b400483bb000a022c129826512364492019c06f07760ee48b5801f00da00cc0498a8b153e001c2268b1f1341024e03783bb230a00cc1dc916b00da00248c381151632113436a8fbb012a09dc13e8093226e0854437893107e607ec120409580de0eec1dc916b230a00cc03691871632113400f8b9f01d500ce03783bb077245ac036800910a61ca404a80eb024e461453b913718c600cc892412780de0eec1dc836b22d503ae03783bb077245ac00f806d12aa03ac20285b7151616ac00385ea81d701bc08a409580de0eec1dc916b00da002413b827d226e07ac1058093134246140dd8c631f76449420381fa812701bc1dd83b922d6007c5fb845d153e188203fc78f00e31ca42b9406f801210ac216856100de16bc530406f80e201bc14b807f00120ee407581bd04d20d641a9842b172610b42b0917514c20124087878b0b2a0252038c0eb077201fc8118009012601c41ae80eb077201bc0049175024e2e4c2154071801201c2049c06f00fe0024481842a80df09340048093019e01b403f8133115e00241dc80eb00fe024c0369023129a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c8818211103620fc1c891c70092441455f888504b90e46881808f21ea3e4c1fc87d122090c9e2d58c7122120c9c11f8f92864f083c5df879b0f1e2ab488240bb82ca02ec042c5171442210c042817682cb059403281e5064e0e4482d432780ca05940f28391220a205c0ce844d07ae440a0b2c17702c900a612b80291559059603280bb2002416c00a8059093e0c9c0fa910722120e2c88140bb80ca43ba042c3310ab2136405d808502c90e4651084450a2e0cc42ac89c50e1a0a0a1adca210ea6021426c4301842a0d8217fc133039605aa11fcb0d019e150c254807513a223920bbca210882145c2ac84d9138a05da0e3c059054905de1ad866c826b0fe44a940ad84a2093c14b828307321b6a03fc065223501e624e823f0269019603c84c100ca07140bb83b3015a071c2218817095211341e383f300fd071e7e38f85017222f47e540ad838a164c2474079898201940bb81c50b06164c2c58443102e0ecc03c8495089a02b48ad8fa70c8a19da0e2c1c5085610bc2888390838b118c03a83910b31019626284c102ee0674032908b040a066c23f4065833a019400081c505b2062c2218817085a113427d885504d6094418e8890838b432c25f90cc82370b64236876510ed0196032811b211608140cd908f117a130a08dc2810389019603283a120990196032805f06022dc424f8351066a1efc90692a90eee131c16c818b06ce071c08d820d04d60944338831d089a46cc54e82ff0145131e867838b21a11316260906f22ba06748ad8817089a2b1a03fc07f07a1130e1c7904e8983130426183a11fe1130e260901c838b071486544c180b611ca24fc2f30f7e0aec24f8872897f11541eb439f952a45821cac395073d0dee24e8134829b083c0a6423f8b260dea09ac8e50ecd014e10883ee80a301440298135112e08fa1efc05f07bd0e56221840309520f1a0a1c5ab190228dc0a1408f811e144423088b7003e0e540f783ea85230aec14844bd8886191c5ba4095897a02521d9c4430b560eca0cec443102e10b42d5819d079112f621e89fa8977016c1524495a38e024c06643b393ce10b42cc83c90a22104c0574205840a168429291c9102e06341d943a185b20e82247c01700f110a634c91c6840b168410243db80ce2c6a180c05f064d081629284430c8d06e602f82a482ef06e40bb85b70b7616841028301085222dc24a83db091d12568ad828120dd0c0600a80131ed22aac2038a3700360fac180842e885312742148139091e12541ed801f08c2054c07843db85020f6c7f24495891e0a04108849d0862054c0f78aab028e1252253c9010676238224ec45f13a112567f2825d2119123e819919d00b60c9a214d15b0852407212ec01504b908162d0836282ef05dc8a2412780be049a0bbc1b9040a45dc247817722e5081610281b8891f16d48bc846585b60e82102c2052046005402d846522e608441b390b688cb016c00a85b522f20c9e179846c840b168443d41b983722ae4193928308ca45dc8bc8205228911f616d813288cb2a8c459928315720d8c232847d211e3f9415d805b05221f247bc447d80be104423e87a316361f247e64465a0de017c3e484111f4d0c9e2d581b9864e45cc0dc9144864f22cc19385a70c561194845906f08ff423c45e904c88cb4a0c2d3862b04e20f74232447d85e60d2400a869b1ed111968ce915b23360b6c58d91f315010c9e4598327211641bc3ec8f7908ca09ac128831d0a72066c8474465975a0aec2d7908e885300541edc05b03e90c9e0f2805f04e20f6c3ec842918c61e8c1a48817089a0c9a214c05f1f8e1046009820f07bf0f7c61b43db84e2017c02483db18c61e8c20883490f923da21edc27100be40cc00a915b053b071c865428180be07d20dcc19b22ee05de45e90b6806b05dc01a90ff03720a7487585bd0b3e4864140429d837200d487585bf21e906e687f817721c606e443c8729001a43bc17d8464850b094c12dc43106ad07d6179882082ef00d42d090ff02ee438c0fa81b904b606bc2cf8f9312a20a7212dc59f21d22a2482c806106921cac7c841f5a1c605dc87f80350b4206e42cf821110f21fdc3948c37051e1f6c000825b0eba22145f241b9812e440a0bbd0ff006a16842df81770372167c8e8905500c2114c1a484dd18d63e320dcc177006a16ec87f828510f21e6439481b90ae607d20dcc2110ae62efc0dc428582ee025c1ed4177806a16fc2dd809721ca436c86e90e702ee0a121e2c20f17790a0657f84db11ad06be1fc875c823310c41f980cc812f43fc01a85b5221204642db90f4806f09c438f4035835e025c01a813b21c60f1401b90ff094e0a0400c806d24321fdc23e842920b625ac17a447d80da1fdc90c85af20b60bd45dc890c850311f4881831b00da207424a8f7320be0fe4516413b803a0a04121827d02761e9c23f804b01ba039454480cd16961e0a1e2c1af006a0f1487f848f093a132434d448f806e06bc01a83c5091e43fa253d05721e600cc27f4429860a1c6487e90f721f6416487c84ff04ee185c22986b4806b43bc0d78097132a047487f8035093a438a01ac11d04861dfc10582cf21c60e2c01a8429000218e4224c2bb220d10a62438f92806b3e4487d80130069025e87f8429089206bc87f83c521c612740108096893b416c036849580c2) (ReplayFast.packedGroup 6 0x1140318139004621e40058015002640740538fa6817f001455191448107113c5f2811907a1011600280490046013c0938c71008a462c00682db154645ac483877d24321d940a684b90606064c090844d07e606240668783017e124c2a180830895053616d877d04a62c548634127809e00140248c7102f23eec009814c823703cc01a4045809e453a002c023000a156426c826b04a607148e38045023616ac638880b1f9a3e142278126823705840118005238e071426c82530ab209ac1b5880b02362c547db404582c200140e2855904d6013c2d58c71008a46d43d091e12312107486141c5800a15641358023238e0f4c7d341bb8476163a0b0c00509b215640118331001e07e405a834b02c106de0dd83d0800b008c00280130b56471c6388fa7068a3f320d6d1c71f61001601191c7009e00d42d58c71029a018c17987a30f7e06b424f82731f9a001426341ad9f4e45841e290b0829b453c8c5814d1f75029e00b847701ba129c09782a68047013c011803501e6029a09fc55918e209ac1cf413784d600ea093c4b918d1046e2d58c711f7102b61988559100a1a9428a8648814f013c011803503ca0cc42ac84d9015a0a5c14183830d4901fe19885590aae1362011c1270046013c03f80a7023604dc845904d05f61ca41934137823604dc1088049186e25443d14137872a432a08dc11b20dd029e09380a7002604dc83c908b20de3de44f6847e826f013c011812700fe04dc1ca90cb216e084406d81ad21a104de0278023024e01fc08dd15b2162084422982710f6e30da06dc04914a5029e0278023024e01fc03181c5009e008c093807f01b60a0435680a681b7013c011812700fe018c1c6845304e20b34859407f80fe42048a784550f86430a03fc07f0026453c06d907721063ddc4f6811a81b709c406d82d910b61e848f091b1039600ea06dc3dd218901fe06d807f210608441f4904a80ff012402f82f30f4601fc52982e281b741b402f838d22a1029e03183352482002c3fc886b10a21e8c138845308220f7c58d8a75014e02943078613041a157423d889914fa196c06d81410525049e011804f0752049c09b801320de04fc7bc4137826e018c093800b064d04de8408127824e04dc1ca804903fe31c4868413788a20124858818b036e31c48b04127824e004c006914f1f76105c58690c301f603e416c918900aa10741058136824f0124093805f00161fe43f482f4824f017c17987bf0f4601248a78273231618b409343a980460ea455190788753008c027848f00c610440118aa3228a0ea47d8448f801a21d48b5447d84220fa2205c7c106450fc643c83e18e521f0413941ff88a20b6c02f827123ee21540ff81450fe224321cac4530f850b8e1c6916c83fb13ec0fe41b789720b8c3ad4131874a1da45d840238262004c0118f7920de04fc845821107d2413209fc4170b5603ec84782bb02660b6c638909080a7113c39840238262004c0f2839500a6003c0118f8505b204fc7e388bd1f96066c1f080fa827f23bc09f8fca80a70e540988001009e0fc420581b708a21f0c02990ca836f004c8c2821121860b6445e82fb23121e8c3cd80fb0eca20741f9887716ce06dc2e9440b8b56033c20b8c71086203ec384840a88db062c447440ba312462c15d82db2362430c3dc92a910ed0fc602783a90f9245ac8b990b707670cdc17d43a98b560a2c20b8c7101f645e4388847c872b04c40098fa70262013c8a780010f924514228839508a2456c108827103d61edc85843958b2e033a0c8c5ab03210e464708046868b0b6c17f42a38fee01b2098c04f026213941518343064f21e4840430192a201b20ffc27108a2470c8db871910be07fc8fe42a382620a4641289f4824f16d4412885100be0d4422a8271024e1d3459282cf09621854308868a82cb115413882a28263013c272813120f205940e2c1f52115059627288ef0f92423c83782911ef104c602784e502ca013c098886b05021e8c3df917322b6127c139919d0b762704941416589ca05940e287c911de21ac3ba8fa7093e3f2a0e2d145093e21ac8bb87a30f7e18ac1398a4722f105968b5914f11de127c8c4413183ea461208dd087117a412a05dc063054902ce13883d2812b07941078130811f16ec34d407f871a454458d919280cb002c3fc8a7480a3018c02f8a12809f01940f2807f2252023c04a91210766449c0278f9d07f20c02027d127038a44a400b80dd00a20fcc27b804f04160d82047c065012a44848339129011e12fc8934095872a01fa047c19d00ff0194805817721c6016c05d912700fe023c8908095085616642268463092a3e740088736812b019405d9127225201fc047912102ee438c805805b03ca185c04a8f9d07f223ac41e8952812b005c0598095085d02ce00b844108c601d4049805101661c2a03fc06502ee438c03f811b02ca448212ec01101920fe410a823f90260d120b2d06708aa1f0c852411b817601940a9861f00620dec833912702ee438c03f900b03ca44a40568617063a0aa4896840b1f3a09040648215140902ee032900b0176419c08d8011047e3e7208dc06502ee438c25d900a817701940bb90e300fe16ac03c8c71224244b408d90a481730ea4852406582ca021403280bb02ca09740e283b301720fc4881425d80ca059405d9001002a)) (q (ReplayFast.packedGroup 6 0x16bc1e5887113dd0b962d7859308261a84574403788aa00da16dc4430afe205a154c3f9042a004433083d0853710c41b941b380b600440d9428b80220a92121c21507dd002622a8271001106ce10a83f906862a74650883f0c0e254a0b5c3f9143104ee066816b02760dac833413b82b604ec06681b3225a05ac85282d90b7616ac941912f083600b47ce800100220dac56f8c812016419c22385430536225401a809d0b521eca0b5c0cd083600b47ce813b224e08544fe816a83670fc409dc0cd222a26540669115019a16fc0d9813b083600b42cf88790f8221ac833824304fa1dfc55482cf053e2d6c159413b804216fc20d80cd0fde003c01a813b214a036c5d39067031644bc2298a8c8367033420d802d14ee419c2df9127004213e413586ed225103360d980cd05160aa455191d103d24132154c41b005a0dac7bc428b8366106c016806108220a747c2421981f644f20d9c0cd03662c3c43a41b388a606cc03080cd0b561014009800b0ff2220c21c41b3819a106c01689951f3d0336066828f083600b47e388790e520bec7c240cd819a44e420d802d0482106c0168f9f0432103489e913b03fe03ea066c02108360334031814c819b149c20d802d004203342dd859f0fee1fbc09d8f7908a6008420d802d006a0b940d98fce819b106c066806100c62c3c0a640cd8a4e106c0168f9f083600b47e680210b7e1fbc01a8f8506ce13e443c859f090a3de413587510fee049a035c329049500b6035801b0fde03942d984070f5e07ec2a1801b150a079c2258af1005a0faa035c06b0ec200d2035c06b229e1f642809137011e462c16d80cd05464492066c00505520c848c6406b880e04e403580cd03f610c407280a520dd0336145806b00c61f642808393226210c41cf86bb182101ae09c80cd00d603962d984070f5e07ec2a1801b150a112c0f3845d01c901ae066840703f610c40318139072a101c0cf81fb08620e342d9869b0b4a101c0fd8431011e006c18f8c1109ba04541da84fb089a114c82883eb05b60aa4258806a871b18f483440cd871a0e8c145840700c6006c1d491c700920334047843109ba20ac18f8305089a44bc8cf914123560ed48db83eb04220b6c5b684b1179d0ea6145840700c6006c1cf9139238e012406680db0d3610c42d284dd1822113427d83eb087e1b2c1e0913a87471d64280439f808a0014893438d84ba0e340318139072a10c429f4395861e1fcc53a8bab18210e36145838d072a0e5e3fb859e872b101c00d8a7508620f521c6d08b008a41a21c1c7c1167d0dde08a904c86db2c0454b90a68453085401d40e581ca08a21b3c5bf166d0d2e18e824f04a2094c135861701b227cc2fe43458dd61ae2193c011029d04ae126824f06ee04ac250430d861a4922149c01105250a361328a7284b3095c1ab41ef84b20a3422f81ee85ff116420487b080d70c7403542f5837e0704135844d06b90bce3b7832285c7227c2f442cd8316140c3a542a785b60a8e0b58b5d02650a7616c83aa8537062c190850311210a4e1b3829307450a5e0f08bdf03c50a4e15a897285030b1458b426788a609c41338b1a84e70df40cf820b07e60d8212ec5bf05350836010839683ff170c53440ad81e602b204ac1c9012907e602c825c83eb133424041cb809227a20e2c049151d06d617e836c835b0c5c27040d38b6e034a0bec04d02f90626079870682eb10f40ba40c78a92031a0bcc4c914f101360268a2482c30174499413f81e61a9207ec5bb01f900160e48004824f018454c4081836a0202090c5b10cad046615d831b0a3e09da05fc2dd070d02961518a74808b008c0028045223602fc8e89067214a114c1388001000a216c3d1874f014a000c08c40bf800a02fc022802323a104663e48f9c821f3e74008900a817f056c8334045800a4484011844f008a3e748e3906704e20dbc8944045842a0fe41f69128804700140279125008a0014011912101b611948964023808a001485282d90046000409f8906817304fc2cf4045800a446a011c005009e449402780f3006a018c00280b92235001601180450242001408c90ca80f701243298aaa8047013c0118121008a004c03d80bf0092430c45e82fb23121e6c31584af01f6207491683cd07e610948c3407b808a004c00a8121004601ec0798127117a471c7b48fcb001e05ec25780fb021e042c06ec2c70d0101ee02280130002048401180dd00f6049e8e38f8480f747440d688bd238e3f2c2d784af01f601ec1e640dd8422004c00a800d07663fc47c2812708ee037406d84a7219a42dc097894f07d901160228005009e46140b080f300460114090800506621564135829d00ba40cc3aa86a482c300140908045009e00d403182f31222432a0a6c7ef006901160a6804f008a430a0a6c81f02430014011804f029a048400a8013229e456c108889d203a3e9c09c847701ba129c097915d09fa21fc1f983ed2289053601181210026471c7d34121800a456c0278045229d02fe8e38fba814f07c47d24045809e07d43f180630069001601180050092011405f8c710242000400a8013024e029c488813fa4321fdc0414127868a4342053c0f315463ec4053902282430014027811b0176011208cc2d905fd02fe02280050092013c63880bf023200d4858813f22c21e8c25c8ad68233) (q (ReplayFast.packedGroup 6 0x8443a8077010200b4050813b1f7d020603b800b010202860098021054a017c0a64081805a00842df813b1f8a3ef410682cf070e053203bc02110ea002c2df802100ee0a6401084cb010200540098f6c8103028404040c9837e0dfc0e040a18b7e008426581bf038209ac22680d52069020601085bf037e0704135844d1fb20d747eb8471024a3f5203bc0210b7e0a6403b80150026020203bc077054a017c01084cb0b7e06fc0e0826b089a0dbc3f790028103008426585bf1ed6107c07a82bb01c501de02c8257023603240e18349066a0e0421b87970f7e211c3a19241056e0ae40e78e8f00ee082c10b880f149a0b3c13582b301420d9409e80808237046c07ac5af004216fc07a411b804216fc23880e3804216fc7e881bf038209ac1cf40bd819208fa005c00b228a002c837800b223602f400580490a02038c08d81b9031b004c7d340bd80162d1c8a2400b801602f489080e30745056602484bc81c716fc0248153074e117c0e2827f146502f600580bd20f2038c05e8049114a01b43fb90b722d605641f08a7482b345e4388849881c702f402488a5013210c422180e3023a05640c7818d03f9063e00a9025204e12bc07d83c10d960c520c6c1c72045056608e9175031a04640ac418d802a408a0acd02904b245f2071c0490132110c0bb8431017a05640718ad9031e06340fecfe120fa096483d418d837206320c7cfb51eca09647d940e3809202642218177086202f400680e30b72063c7ba907f081a41ea0c7c159031e127c02c805f1ffd063e8148fb7038645fa071c15901c611c483f40e382ee038c7c8818d9ffe070c87c40e380be056424f80e3205102f602485bf24fe04ec5518501017a3eec8c4840d230902f6006815303820dec20181c48017002c5a39120810b016446d406388a641e2005cb47010a1cac03190790e56002c1ca818d084602f40098fb6831b01f481440bd8846205c22190fb217a11340fe842c80171cac05e8171001502f6030805f017a4082005c00b10f245aa031c2bb031a3f847ba80ad0026416424f806320ee06740cd907a831b063c1ca822d00be0632116c2bb1ffe3e440ce90f703371004503418f831e40847d780ad002600d402f849e831f01840c6c49f02e3004c7d84085968e021203ec19b0b5e12bc07d8ad9031a026420c844100f9038e7db90bd22fe062c0e187e70771021600a907900b21cac7d8808522d645d412b82d5070210c438885af0131021602c8015066a1d0c5069174809729dc0254083802a004c7b3404b84fa012c0b8824d15a615641978a8901c608b41e58253063a04b400e8085048e020c8a2914f089e063a123d1792316113c12340e394b2038c1344083855e0af4182806d00020b748e187f7216e020c8614247a2f2467433b8fcc831f456c7d386772289056600a80131ec9051600a80131ed1038e00e827901c504e60229118809729dc0ac814507be012c8a2914f072e0f52025c3df028a0c8402585bd08b61dfa025c14507be0c8409c83cb04fa00741a28b370b7205c4569827706660e6c1ce833d06f2091c41a804b01f645dc0c791a6868b05141ef8321027205641e5827d003a0d142dc817115a609dc199839b073a0cf41bc8247106a012c07d90ce868b0c843bf82cf05661eec38a90c3068a43420a2c15907c604b48c6806322f6113c8b191ab21a612e44478869028a2a421f1ca5f15110f862188c8887bf056408d8a8882b32a2434c815887bb463409d916287ab01cc8a743a38746446a1e5c04522410abe18d82bd0f1e0b3c53181ce835706ac15742e385c617aa172c5ab0b720b941e2c5930d3e104c57440f1803e11840a384cb01e1051e3ac8146876b16fc20381c50e550d8e2d78362874704ec892439f889a0dba1bfc26b089a03520a3c4071556054c0a340bb883602ec01a4213873204aa091c5bd0b1102f60568034808b446c1cf80bd0246449402283a32149011602488a518e201120d4c6fb1435048e852912f224a113c07980351752084c190806314a20f8c3fa884123c226f205ec39f0092003405e8099088610f4018900b20ce01b402c8455243223ac1e88f9d07e60fec3c140bd817a04b488a83a1214902f602481a9009e02f40428099088605dc09190a481830b7443b40858d32021205ec04f22290216042800d04fa05c4126870b15a602f4060832f04d2118c44b837f121106a685281a9225a44bc83383b388aa15c20d4d0a50d3205640d4412b825630341348251073a0cca0acc00d04fa05c438580bd095605641bc85f0873f0e7c85283b320ce0ed489283c5224e06bc3958f9c878b419c89285ab06010ece1cf90a520ce0ecc1dac29d22290ece833872b1f3a0ecc805819d02d6449a1d9c05905150e7e852839f025a0e8488a43ab8b6a17aa022d127008a44521d2c58b0b0614621ccc399074a0a0c56940d580b203521d4c05911d50e7e852839f074744b41fe9124873f42941cf804f072a048e896911521c6048c833845508d90e7e852839f035306a4897912d222a12e452483e110d90e7e897912d0ae2048c22a9066872b0d6c0bb438d885a06165c38561030a1472172cc950b720b943174197885610bc28988e4831f12e40cb414b8642052a01bcb1b031e00da1a8c2530535035600880c901aa0d421b3c05d05150d0e03a89d085f7) (ReplayFast.packedGroup 6 0x430a075c72f240a099411981070119032e8aa80cb0bce0c7c34680ea8253094412f832d008d048e04881010b66048c092c30100c216cc7d88305236e0a94008902304ca1b8c1358b6a82472b7c21880a4823b16cc8ac8fad037a08bc542830f0862094c80f87430681040606781010e5a0afa08ccf8900222ce2088c1110b660c0408a90c082230c048a6410fa2c616cc08a90d2818f12bc07d8a2508760b2c2f280c707fd027664084ad02a628dc04e41058b6a0f12078c15301e103960a380e481fb051408740bd802202f207bc69902b103360e480cc81db0b2c0b740e38436002a06ec04b2229014e0e4805281a308dc140404b8096002a064c46301a1000e83380452242002c88a8003009e0e8a001c0452242002c88a8271000603ec4f683f3080a3e74894886f224d000e0059115008a44840019125225e44ac89486cd07de050c89382150782038c7ce4003808a4484005911500063e7400d87ef0191000e0ad806100164454852800304e2114c56583588193106c8978035059a4292060c5af087612bc5f9800b073228dc22181970255028605087ee813b225404e40af95be320406981e70922115a041c01b080e21fc00780490c3501f621e844108ae1acc0574077a1a601cc861400b80160114029c05300fa01dc0058019000202e4007405380a601dc03e8105002a3f8c00c801501b9014e005805301ee01f2029c07d00a601dc00a901d01fa453a029c0c9010601dc03e800b002a000400c80c100a603b42de8019231a1fbc01a90c300da0c840c5874f001e0af42338a2280a740ac81d80530a06053207bc01901db25ac18040c18032030400740c980fa020c00c800b001e012445280c1829a012403683010eca462c06090c2810703b4041807700fa002c0928015003203244b580990862047407b9033206a40dc36683c081ef005409140ed810601dc00580c9002a40e47f883b32075020e03e800b003225ac452800f02b2026421e84410062020c07689cd0b4a239428889c503ee2c2436484af06560bec11580f6821b16f41738019041102ee0cb86790609020e00c800f02b210f4018844101da2734472851103ee27140d483b105de092419582e1040d01de03e8077111a02ea03bc08300fa01dc082c0fd210101de03e8083001642047f2811d21160064846825712d601da07ec1590e55020e041888d00f9020e005807d01060a4401a408380320414152407d821a004c7bc800b0106043403e814508a2000439884dd060213ec218804902f6059c2c284b6810701f4086808300263eec0648144810703f40568082821b0434837800b07ca043408882a500b2453c064901c82230444086807d001618ac08c914e8223056c005810d1f4e04448af915d229e458c0b580c91432456c80e83f30b56095c14d83c88223043403e8129229d04360058111021a049e0369219089e06da086c11100fa049c005806d24320c8c3cc80fb07e612bc079908107a211340cb84f7021a0ad4163870103a5049e005811108aa01b490c81b68247032481d4119872a048c2954111824e0464088815b231104f612b8372825305dc51084451086145c23b8331138a1b9c09441118222049e08c908e8223002c03e811101fa0464064903700b2121a088c11102323dfa088c2db13ea2dc41918059143a3dba07eca21088605da03ec07d031a01f487781b900fa41ba045c159001d01f603e80131ef2002c045803500fa004c000845501fa3f2c2458fba81fb115413b806d063a1d3c3fb8789024e03fc7c1408b80fa004c07e8f930016004c7c2800103160514221881713ea10b45c3877b029101f6045905b0116002c03e8111211e12bc2d783cd08624204272811b889e1372088c4e5093d01f604580fd001a002c1e7807d124e016c84782bb1ef23f940cd819d211501f607d84af0b5e191c8e4844100fa2b8c3408696811703f40058455052200d404580fb095e16bc1f991c9010a2592045c3cf124e0214221881703ea10b45c3864d0ac211bc244848d078e022c081810704a611244b8864b213903f600580fd0222004c000800f01723eea088c00f02b2051207ec0fd006a0a9482d8105801e056404240fd854a1394152805b00be037600781591fc9020682d805b1fc9002e040800b2241020600583a30042132c12e800b07463e748338081201500960c48b5318e9002e012800b2289035663a8189062649e2050c4af01f631d406e81888017009483c800b004a028406a80fd003213fc3f78bc281fb45c400c87ef063e00d45e190b50ef2052a06ac02502e2056c06a40f58f3a023206ac0a1004a45aa050c00b01420326221881702b21cac2bf8443102e0564395838d001d028601280a12045026e27b841880ef096c04c402580ee00948374077804a01dc016914f08f23e9a03bc021099616fc01081c108b211340df826b203a03541da8fa6804b002c03b802502764202012c09b004221d42df81530042132c01281bf038209ac13d8275089a117c06482f501ea03f44f8830d015e10b42ca850f0a822b8c0238353022103d684c836f2129032684b836f2135026e01085bf01920bfc2d5840515622a7c2d38ae908be0b9404d40e388620412064c153004216fc0df81c104d611341da8f7b06de3df205ec0590179028602c8472810316fc01080c880ef)))) (q (q (ReplayFast.packedGroup 6 0xef411e83ab1579025e2b080430b1a039c28e817b2455010e2b0875708ae0dc41e38043021501de0798417019e2c34039843d0952144c01881970ade05140b481630206015c11d82d080e716ac03e809880c7110c40b842d01160b6c0c24039885a10ac2318b94806b00d401c84af0036453c1478fbb161a430c23e9184806b00e403989ed087610c407d83f3014e20ac01a80f3238e018a039c01b007210ec218807301f60fcc18291c3168a45147d881e9216d01ce1ee80cd014a20ac837889d23a1018e1ac83050fe6470c53a8b4520f100e601c801b2312430c18f91e1083a453a01cc01b007200b41ac831f0fe6478403191c701e600d403b807322ee451420e90b680ef46a4425916280c7006c01c802d063e47841ac87f3021e018c04b80cb04220fbc063403986360c7c191878f23c202cc048810700ee00e48af81e91f9500e618291c3063e478418d878f05ae01b420e8ee11dba3e9c8a2820f0026055c1e98a31089e087c1e881d105be0b4c08b826d067e0fdc075803901ae1c9a03bd0cf1f0a01dc8584107a3a2033444e82f71f4d02ce08480b3053a1b62059d06f01663e9a031c06320f2041c21c82110862033c8b9410fa126018422983ef09ba084421880cf233d04267c280b32099041e1f7907881e31ca4631826b04221e6440d824d002a094c81b878d2039034e1968109025e011a065d19b22b6107486540c9a3323f1c0b69032812f033c21885ab10560c0418f809723c203cc8e380c7a0de1b6482640a787ba46343ae917a813b01741a4407785760f9a020c07d03f622242078456803f16cc03b401ba252001e0f2801b013a007c0038041037a08bc2188253014e0dcc06383a106ae4352063c37306ae4592053c0a707420d5c86c40a786ae459a01dc20b007501de08c90128083079400f80070b6603440de822f11f601f412f804700ee0cec23181a501da010203bc1e5003e001c1178253037a10c48498373211d007e02680c701a5001e08380f10222043c00380c9061e1fcc2d9801f022a433c86580a7238e01dc46b40a78b6604547c280cb04d608a200fd15b035e3e9c8e3889d014e2952003c5b3005a007c3f78007022a433c84e83210776140c8614007860a208c8ad915f1f4e1b3410a83c112f6001a08cc1ad052d041e078810f020e04468a783bf2185041e06880ed0b6623ec19d836b0192041c06590cf1f960b64137903700ba0a4a065c5b300da28ac1df82a323c220cc7c280cb01d60ac41468ff0820f3e9c03680eb14a903c683783bf209903b611c8417002e209a065c31d0556032c12540eb80ba23aa064d145077e42da053c4351055027604e804521460e8409c409d80060e8c01bc01f23a2051c26580370092032201bc01f0fde03c200dc1e50122000c2d98037013a006c053804d0c5e17042d340a783ca034c053841b037a08bc218844304a616cc0758373060a0c8c03691c30e7246dc076816507063f6c8c082a9208103b68a5916522d207c47d540eb8b66047418283230222470c39c91b707063f7482182a92305029e2d98305064601b48e18739236e03ac0538a85029a052c1c18fc3055240c2053d14322ae029c8a840eb8b66049200dc09d006e024400180eb003600b43e484cb02a608bc1fa807a81d7079406980eb037a08bc218844304a6059c1178253037a110c218812a81d7079406980eb060a46dc0918107232e46548ac87fb1f8903ae2d981e501a603ac0768267020e469a076c1e501a6041c08c40eb860a0c8c8db871901d603b458d8aeb1fb903b61c191ac81d7459c2298a3c81a720b451280ed053e1f9204ec0370122000c04e80eb01a607940be85b311f605641188235008e05bc0de825518ca31bc0a486850b061aaa0b7c16f097e041c8b7416f820e46420acc159037a08bc218844304a6059e1b98357207a0b547e84165a07a3f441d4917c82b30c148db81070245053681083271f5d052e8b68fbd075240b2049c14903f60f3425680928293110421e80930b2103ae0f2817d01a616cc47d80eb037a08bc12a84310886094c12f812b046a22d40238c650d0a31b4355412b86ae04467e982d5207d03ae8b884bf2329034e06981e502fa041c2d9830122ed034e2d98110813b02440018037013a034c07581e502fa16cc0478119060a0c3c08a91b71052048c0de822f0862094c62090d4824746445758fc082333eac121916481d704ac08985b3011e01b42d980eb022a3e0c1938fee81d73e9480d8b2d0515034e2d9808f023a044c2d9808f077e0c1403691b7186e034c0a780111f11034e7b88215207d0276048800303ca05f42d9809d020e457c08a90ce813b16cc047809d00c20efc15285b3023102760308fad150a0a2c80f40378122000c063809d01d6034c09181bd045e10c4129814906e645dc8d3803722bd0526075814907b646aa0a4c09102020472091c1492319034e06380d119022b7c06984a9087a1a9c43040eb812204042d9841b024a034e08080c70b66320456f80d3095a1244075844a813b02440018101018e16cc2da810f024602740898149037a08bc218825306e645dc7e5903702ca32120a4c10723110516289832d02d104ae0de8351045d041e2d9831f07de20cc10581e103be0ad4065c253030d027609180c70b6a16cc2028c8115be027424d80cb053a) (q (ReplayFast.packedGroup 6 0x121455a831d227a09441278363181901be0e4804b227e44d4036921906461f040378ab5214d01be89e90a700de03ea033c11f1f19018e142822e80ab10c40de405180c2148a027c0ed020100fe7e58fc906e63f3a01ac6cd0da228aa018c0b10499005e00b8bb0805309940bd80df11f6302c1d6402380a2058487f401f8252093200bcb5524a90026030805d1fcd001e47d8231046a011a002c007000a005c02783a3003e001c00280170006013c004911f2246008c8e3911921463e6c16c833715c1007e0038005002e000c004836b2241005e00f80070b66005c01a837a802f00a400f80170012451c0de822f050a452200fc017000e16cc0048a850062007c18291b7229e00fc02a91d101b6456c7d3916115ca42c202ad01906ce3e8a018c029006200b400b8305236e41bc8ad8aeb1f4d00c600b8009228e41ac14483d7229100a6003801703ca00c40048c770052451201fc02d228900d62548bf2802f005c01a40298b662a1403c80ae802f079400380310b6618b400b8a5300a9005e2d98a85000e16cc94185bb18ee002408a80170b6642e485d8fed16060ab200bd0b50013001c00280450052001c2d9801700120f3c00f803f060a4584858914f2386136a01fc5b3037a110421e822f00c6097c0a484570f5e026c4fc82c5007e0d3412840638b060d0a014c01722ba001c00b85b300120c144118c7722b6185c09a8fa7238e03cc0144055837a020421e8c710292115c3d7809b00aa27e201dc43500ba046a00bc007000a011408980168073111c0704017800e00140f280170062011200bc007000a01140048017000e16cc2ac88fb04d60cec162803b2025005e0038005008a005c01ac5b303ca0db4151402991f608d4253401f91f60344014833b0721005e0038c770b6618b400488fb03ca018c039805503c6404c00f820b149e003400b400983ca001c0028003006200d483781e5000e001400185b3001200c401c80350602453a018c62b00e200c201ac009000e001400185b303ca00e401a8376807303cc28b807e806b07940038005000616cc00480f311f6136412f80350072019a01ac5590c5a01fc141815113b100c6257804d024100260038005000616cc5428007000a000c2d98031037a08bc12f8009046a020c1a688b50a2206a2004c075006a41bc8ad8009097e3ea203ac031000e001400185b300ea08d404185810a2223ec11889c5008d01d60188035000e001400181bd045e10c4129807521160d5c8464075800e00140018035006201d403e84651f9a07e481c407d845e094c0de84311f8e0b548194075800e00c4002800303ca18b40be807d00e9020e2d98092810318b42c085110de62c2203ec5b3046a23ec11881bd045e21340a4834d13a501d600380050006079401a803102fa18b42d981bd045e095421e84a300aa404c14b831906160c4434286f308ad0156162805480e716cc11a804d000e23ec1188063008d00c60188073007241ba039d14f0063001c0028003006a16cc47d8031009a08d4118804700c60794178806717a60f3c235803921220db4845908f089e15da01cc007000a00e40014067800e001400185b3054e462a031c32f0b6618b437a86c90d86054437340398b660c02018c035006200e40b08fe505163de202ac05503be225c122405584be22d41a68b7e8073420c87f8f7703663f8a018c007000a000c2d9803506020f3c018806d097e052a01ac007000a000c06885b311f600d40398063081e00e444484ad08ae001400185b30052011c37b8c77113e103c19786e718ba274c2b285a50c4617a4105806700a900e60038073081e16cc01c4063800e001400185b311f603440398029008e0cbc63b80350f5e07ec25484ad0d4e079c225884d0a36018a039c62b00e303ec0b98a2480c71b1c248864080ab07b40f582cf04d60e2201cc8fb01a200a4023832f169221341c286c4806b16cc47d80d1037a1104117807304be22d4288834d18b9005e09b87a6800f005c0e480070b66457408a90cc80633efc121918e8053097c11981de8037068c0a24017806a006c00b85af095e03ec21d91c9005201d403e80a4805300d400b843b18a616bc2578175239203ec00d80c1007203f40148095083213d41ff82b508020742014c01b006a005c2d784af239203ec21d80c1007210c401483f303ca1acc018403987e616bc8e481e5161a105404080318176084a00bc0350062029c00d801706461f0407880ca802f00d401881e50072471c00b8b0d082e03e40dd8055041604dc1754031806a00c42218817085a022c07b809700c500c603880350036026404081530062020c052c0fd071e032204cc0a5002a0262052d033206a12fc7f2409980da0e3c04c814f211502661c79032810345cc8118015071d01de042808080e300d400d85ab033a02642188077064601c47e58fcf1f9204f47b440299f6245d483c8029204501de01a819d03ca0e6403b821280eb12bc07d843b0b5e472403e8c530882471c00b841501e601d45718aaf018a00fc1ff8c390cb101f622084170d6601f403a80a5085e2b8c2b2924b03961a5a053c443102e1a642168429001e2e1c4bc8463118500e62d58039014a01f4530842a814b160c2318196807316ac5718039087a01f419c858308c6492421785650396030c1aa81310c12) (ReplayFast.packedGroup 6 0x6c023400d805600341d08028801b00c40068095001a00fc89b8983006244d401c8001017100fe006913b130600e407b81bd045e4054218825300223e7c027803786ae44e2018c0f3001a0124018800501ba260c01c8037007e40540088f9f072601ec396822e807f00c4002811301b900de0728f9f0022044c80a402b801a0014898400d809600340158037005201243f7925700a600fc8a2917921ea02fc8bd403f809600ac00683af0052012492b804d060a208c036921905f20cf4105827b00a61fbc02180450606064c22683f307921e0c218852f03c648141298a4f007e12ac1fc807711d640ca026c04d033100ae2de802a806f00dc0254045a33a3f34433808e808701241b480708057012400688fb060e06c2014c005005600a40248035008a010c86190a72196495c0d781791f09010e0158035008a00341d790a6805742dc0158005214e00de0248056805f098c035402b8096010a014d0cd008600bc014802b009600341d78049217201fc28084d106fa0fcc7c38ff3041602f401b904e8057012c0158617061e1eb413990bf21821bac1ec860b04d61134579842f04a241240af80268053010c025802f079e00a446b8ff100b601b447580711f0900a60258205005100be0028035005e019c021c005214d00ae01880050cba012401780430d5a31c401588a5037a018c8554043800a00c4017800d008601a403c90aa80d30014018802f001a01a403cc307045e098c0d84069a15a0b040de822f06a244f2021c005006200bc2de85b5037a42ac03190a880530124006844316ea03bc0148afd0912055456d402f80964282015c0492152436445290d6804f019c11785b3060e11a401385b9044e17a41768c83068d009e2d9809100f206f412a81ef00fa160c5428071083203ec03c81bd04aa07bc2d98a8500e2024403e858308321ebc1838469045e128c92b82f90d560d1c45a835f18ca09ec1bc8043010a0a9412a8685037a08bc10e825308622a140388307012203a40438325004e00bc0158a3f14fe2752015c02b13ba276c4ef89e113ca278c26b85c50d5e06d2015c02b007d00be4178a2f158a275c5648aa105fa01a414a4027807e00440178027105e2f0450b8a0b0cc63fd2043c087013e00bc01f40878a12282450a407d972a1bba02bc1bf04f60be2021c07d249900f664185e88073044c25d90148053111c044849703f5009620582b0800f05ec0798043004a00a42568039027e058c198832d000e146201cc02501e6003c021817b015a00f41968985000f161401c923b0b6611d40038b2a807300940018031800a00d2014c0f3001e062463a831300521a0404d80a10f5e0352014c18918ea0c4c012813f06520cb4023809904c2021c04b8030804b00a402180f3001e015c01e8329014205ec01c81a10152115c91d80248053015c02180f3151200140bd91c723a2058c1d283b70052099404a402981e62a2400291d111160f0c014809480af03cc0078559066202d409f404382f603cc0528043100a058c21783791405010e052851300860574324825080870b6c09f832d01e61f54053824d04c2011c0528513001e05ec069812f02fe062402b842b0112039c02140578e5a138c02b40a7827e0924221888a814b03cc1ad800f02f6471c4bc80a50b52029c09f867301560762053c0b50e6a0942052c163016e10ba04dc17b010e025c054808d24920e74210409982f60224150888a807b05ec0798805027e159428c858b0a7614f40c48089007a0eda04bc0f3010e00f40074095806a0114888400b8b66002a049c5930d4e0b0a047c3f90ba1022e00582272106002c105822506c20fe47bb4083844a0782040ca85009501fe0cf804a80fb0c4c18b81e080f3164c2c288e5037901d692b805280e71eac3274071844a13240bc81e101c60c2413e8b8c80df09940eb4053860e014a033c307045e069c1a6834680a70d1c19586bc806b01bc01a812d00a500d689881c9006a019c037803500e2050c0e48241227644e47cf8733081a07fc10c40718f9201240474067827644da01ac035226e01bc033862d148e019c037831b245a0c8c3e0862d227201c403a913b00e60d2c1584071863648b4182882305e60aec89d913d0b5e10ec257842701f5019e89a803500de01e489b806f0b560e2c082832300da1e643e0921900ce065c226807305620c74128824f07a22e4c12983f3143e0eaa033c06f06461f043cc838b00e2004c03982b1063a093c12981cd041606440338fa080f344dc18d922d06461f04038801500ea01cc158913b22720c74127825304a209ac1b78079089a205c80b40798c2e065406c4075802a18a42d785a7040a4052039c2bb227901c617982bb227a0ad431485af087612bc6298658806b01bc01a91350c5a291c227806d06460c6c3fb87c1245a44ec038847722720dbc30b826b04a2093418e832f04a6098413b82b1008e17f489e82b50d3a1b2c2bc4071889e050480a403580de44d48a083052386113c0388127227644e489e83d105761b3401a83f314220f02038c38b22760c148e1844f227a0aec01a8a9307a10196030806480df0724025913100de07240258071019a44da038c1c9009644fc03781c9009644d489b806d2432136c853406f8392012c89881c9009601bc89f81c9006e0e6419187c1214e))) (q (ReplayFast.packedGroup 5 0x11c000827b056a0944000801b000d002e000827b0082075410183750055001e19187c1063a4a2c0094003808200041838003001a09940038049011a060c00582c500a61292005c04104ca00040ee855b0441000e000804900020104001864f00160002001c0010082000c00880158446404a008c0030082000400885a111f6020c00b4011808200044008001000600e400b834f0055000e000804900820b140008053060e0b24023827b007e000c00d8015003e004200ac04100020b1415a802b063a0092008c2890e6200cc35d90f2801f007c00b4009803e09340ed801680070004025800100360c1c0018011001e1eac26480090056008c13280f4801f000c000801b002a1cbc90282b50092003c0f98bb3063a009402890ff00be41b200ac0010006006c02480228023000c000801b00a60e6c11180090e5e01c4011801d0ee209f43d38bd90b0a12340d540098002088c001801b0f5601bc01140038b66000403a8001060e000c2dc82270012098c008804704f6080c1748a25002216b411385b905c62d940498b5e802316b401e8c8316ca0b0a004c001000616b400882f88007000418380030ee21fbc00c8009011a060400880470016302a009c2b10512450c7d28a5d22a1004613d8ab680131fbc00080190042000c3b8801b0012004402c902d1ece05ac8104011a10a41dc0458bb680130064010805d00c200247b181af1fc1000e00080730002099403882530036000c0088059205e40b41ab843103f609cc1f98a192041004684190852112185c18d8357245a10c42fe86cd111212bc847400380ba01840048fe91ec606bc1398fe08003000c00880dd1d763afc00d9137004e000400980151f3e429c018803721d641a489d818b08a20c3c24187a909ba490425984b50a5210cc07f82870145009e00d9137004e00dc7cf801101ba006c89b806d064615f4875809d00610046001801b226e044c89d803b2029000e89a800f002200d40014011a26a00a489a8113005e41a400d91371f3e4054008913b086a0192013c15b20d1006e013801b202a010e0218a850081010e2d980408037006c020c03501b90036006872a802f003400b4039801a495201bc00d238d003e006800e803700340138055227616cc11788fb04a6097c01b8011007243ac1ab913901a2006c0204037801a08bc129802722763e7c8e38101006d009e02580430c9e00fc0258043010201c40138049008a01b2024c00d1511011683c80771fca23ac7bc40438b66012a01ec2230b7200f201fc00d168d00c60039014805f00348e8401f805e007a015c3470095000e5938091000500a600687c88037) (q (ReplayFast.packedGroup 2 0x1c001804300820004183802b00720d3c023827b0011001e00081790081000e001804100020c1c00d82b5058a0b24023804904f6001c00c802d044a0434100806d059e04cc90c90af22ae450c1448302800f01041628001060e0b240238007008200042dc800b178d001e02080030002012418382c9058a) (ReplayFast.packedGroup 1 0x50002010400380030029001e000804100120be413d800311f6001c021800e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38163 : (runProg 6 (evenMask 217) (s38163,get4 s38163 0) p38163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h41 h50 h51 h53 h55 h57 h69 h74 h75 h85 h89 h98 h105 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38163 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z6939 u41 41) u105 105),(R u1 Z4 1)⟩,⟨(R Z983 u81 81),Z4787,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1845 98),Z5345,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6096,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z288,Z3869,(R (R Z7145 u41 41) u105 105),Z288⟩,⟨Z1191,Z4968,Z1191,Z1191⟩,⟨(R u48 Z2048 48),Z5537,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3046,Z6338,Z3046,Z3046⟩⟩,⟨⟨(R u74 Z497 74),Z4203,Z7465,(R u74 Z497 74)⟩,⟨(R u32 Z1426 32),Z5068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2310,Z5710,Z2310,Z2310⟩,⟨Z3264,(R (R Z6576 u41 41) u105 105),Z3264,Z3264⟩⟩,⟨⟨Z705,Z4511,Z7794,Z705⟩,⟨(R u96 Z1605 96),Z5222,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),Z5857,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3454,(R Z6764 u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7001,(R u65 Z130 65)⟩,⟨Z1016,Z4901,Z1016,Z1016⟩,⟨(R Z1894 u53 53),Z5366,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6146,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R Z321 u3 3),Z3977,(R Z7307 u75 75),(R Z321 u3 3)⟩,⟨(R u96 Z1241 96),Z4992,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5574,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3092,(R Z6384 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4247,(R (R Z7532 u41 41) u105 105),(R (R Z538 u3 3) u9 9)⟩,⟨Z1485,Z5086,Z1485,Z1485⟩,⟨(R Z2346 u105 105),Z5746,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3324,Z6618,Z3324,Z3324⟩⟩,⟨⟨Z765,Z4633,(R (R (R Z7824 u41 41) u105 105) u118 118),Z765⟩,⟨(R u96 Z1647 96),Z5254,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2506 113),(R Z5934 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,Z6817,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z175,Z3810,Z7034,Z175⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨(R u98 Z1955 98),Z5391,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2976,(R (R Z6252 u75 75) u89 89),Z2976,Z2976⟩⟩,⟨⟨(R Z349 u69 69),Z4023,(R Z7369 u75 75),(R Z349 u69 69)⟩,⟨(R Z1330 u10 10),Z5015,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2215 u41 41),Z5615,(R Z2215 u41 41),(R Z2215 u41 41)⟩,⟨(R Z3152 u117 117),(R (R Z6424 u41 41) u105 105),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z627,Z4355,(R (R Z7617 u41 41) u105 105),Z627⟩,⟨(R u32 Z1531 32),Z5145,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),Z5788,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3373,(R Z6654 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4713,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1752 98),Z5271,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2626 u119 119),(R (R Z6004 u41 41) u105 105),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3561,Z6860,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3850,Z7079,(R u1 Z207 1)⟩,⟨(R u85 Z1124 85),Z4942,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2016,Z5417,Z2016,Z2016⟩,⟨Z3006,(R Z6292 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z383,Z4121,Z7403,Z383⟩,⟨Z1379,Z5042,Z1379,Z1379⟩,⟨(R u48 Z2259 48),Z5671,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3206 u118 118),(R (R (R Z6507 u41 41) u89 89) u105 105),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z665 u69 69),Z4435,(R (R (R Z7716 u41 41) u89 89) u105 105),(R Z665 u69 69)⟩,⟨(R u32 Z1573 32),Z5195,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),Z5826,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3425,Z6712,Z3425,Z3425⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4748,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1801,Z5306,Z1801,Z1801⟩,⟨Z2672,Z6044,Z2672,Z2672⟩,⟨Z3644,Z6892,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R Z6948 u89 89),(R u1 Z14 1)⟩,⟨(R Z988 u81 81),Z4816,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1850,Z5349,Z1850,Z1850⟩,⟨(R u55 Z2807 55),Z6114,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3875,Z7151,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z4972,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z5543,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3050,Z6348,Z3050,Z3050⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4213,(R (R Z7472 u41 41) u105 105),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1440 96),Z5072,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2318 u41 41),Z5720,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6590,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z4571,(R (R Z7800 u41 41) u105 105),Z724⟩,⟨Z1624,Z5230,Z1624,Z1624⟩,⟨(R u112 Z2476 112),Z5862,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,(R Z6778 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z153,Z3764,Z7006,Z153⟩,⟨Z1021,Z4907,Z1021,Z1021⟩,⟨(R (R Z1919 u69 69) u97 97),Z5374,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2921 113),Z6158,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z331,Z3987,(R Z7326 u75 75),Z331⟩,⟨(R u96 Z1247 96),Z4996,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5582,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3103,Z6396,Z3103,Z3103⟩⟩,⟨⟨(R Z588 u10 10),Z4259,(R (R (R Z7547 u41 41) u105 105) u118 118),(R Z588 u10 10)⟩,⟨(R u85 Z1500 85),Z5104,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2350 48),Z5760,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R (R Z6630 u41 41) u105 105),Z3328,Z3328⟩⟩,⟨⟨(R Z772 u75 75),Z4647,(R (R Z7831 u41 41) u105 105),(R Z772 u75 75)⟩,⟨(R u96 Z1651 96),Z5259,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2550 113),Z5958,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3512,(R (R Z6834 u89 89) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z185,Z3817,(R Z7059 u75 75),Z185⟩,⟨(R u85 Z1070 85),Z4930,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1968 98),Z5397,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2988,(R Z6264 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z354,Z4033,(R Z7375 u75 75),Z354⟩,⟨(R u74 Z1350 74),Z5019,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2237 u75 75) u105 105),Z5648,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3157 u117 117),(R Z6432 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z640 u9 9),Z4369,(R (R Z7700 u89 89) u118 118),(R Z640 u9 9)⟩,⟨(R u32 Z1535 32),Z5154,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),Z5805,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3382,Z6666,Z3382,Z3382⟩⟩,⟨⟨Z883,Z4723,Z883,Z883⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5279,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2647,(R Z6012 u118 118),Z2647,Z2647⟩,⟨Z3589,(R (R (R Z6864 u41 41) u105 105) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z258,Z3855,(R (R Z7100 u41 41) u105 105),Z258⟩,⟨(R Z1147 u118 118),Z4946,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2025,Z5463,Z2025,Z2025⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6306 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z400,Z4135,Z7414,Z400⟩,⟨Z1404,Z5053,Z1404,Z1404⟩,⟨(R u112 Z2273 112),Z5684,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R Z6514 u89 89) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z670 u69 69),Z4463,(R Z7730 u89 89),(R Z670 u69 69)⟩,⟨(R u32 Z1577 32),Z5199,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2433 112),Z5832,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3432,(R (R Z6724 u41 41) u105 105),Z3432,Z3432⟩⟩,⟨⟨(R Z958 u51 51),Z4756,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1812 u97 97),Z5317,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2676,Z6050,Z2676,Z2676⟩,⟨Z3651,(R Z6896 u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3724,Z6957,(R u1 Z36 1)⟩,⟨Z993,Z4848,Z993,Z993⟩,⟨(R u98 Z1857 98),Z5356,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u55 (R Z2812 u51 51) 55),(R Z6126 u89 89),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩⟩,⟨⟨Z300,Z3879,(R (R Z7156 u41 41) u105 105),Z300⟩,⟨(R u32 Z1218 32),Z4976,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z5547,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3066,(R Z6360 u89 89),Z3066,Z3066⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4229,Z7492,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1450 96),Z5076,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,Z5731,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6598,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z4587,Z7805,Z738⟩,⟨(R u32 Z1632 32),Z5239,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2480 112),Z5868,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,Z6784,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3771,Z7014,Z158⟩,⟨Z1027,Z4913,Z1027,Z1027⟩,⟨Z1924,Z5378,Z1924,Z1924⟩,⟨Z2946,Z6168,Z2946,Z2946⟩⟩,⟨⟨Z335,Z3999,(R (R (R (R Z7346 u41 41) u75 75) u89 89) u105 105),Z335⟩,⟨(R (R Z1279 u9 9) u57 57),Z5000,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2189,Z5586,Z2189,Z2189⟩,⟨Z3109,(R Z6408 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z606 74),Z4299,(R (R (R Z7581 u41 41) u89 89) u105 105),(R u74 Z606 74)⟩,⟨(R u85 Z1512 85),Z5132,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2360 48),Z5772,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R (R Z6641 u41 41) u105 105),Z3337,Z3337⟩⟩,⟨⟨Z777,Z4679,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5263,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2557 113),Z5970,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3530,(R (R Z6849 u41 41) u105 105),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3824,(R Z7066 u75 75),(R Z189 u66 66)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4934,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,Z5405,Z1990,Z1990⟩,⟨Z2993,(R Z6272 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z366,Z4041,(R (R (R Z7381 u41 41) u75 75) u105 105),Z366⟩,⟨Z1363,Z5029,Z1363,Z1363⟩,⟨(R (R Z2241 u75 75) u105 105),Z5657,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3176,Z6444,Z3176,Z3176⟩⟩,⟨⟨Z648,Z4397,(R Z7706 u89 89),Z648⟩,⟨(R u96 Z1549 96),Z5183,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2402 48),Z5811,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3390,(R Z6678 u118 118),Z3390,Z3390⟩⟩,⟨⟨(R Z907 u50 50),Z4734,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5286,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6024,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3614,Z6871,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z263,Z3859,(R Z7122 u89 89),Z263⟩,⟨(R u55 Z1167 55),Z4950,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2029 u119 119),Z5502,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3031,Z6320,Z3031,Z3031⟩⟩,⟨⟨Z405,Z4167,(R Z7438 u89 89),Z405⟩,⟨(R (R Z1410 u75 75) u89 89),Z5058,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2280 112),Z5695,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R Z6526 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z692 u10 10),Z4489,Z7775,(R Z692 u10 10)⟩,⟨(R u32 Z1581 32),Z5203,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),Z5836,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,Z6730,Z3437,Z3437⟩⟩,⟨⟨Z967,Z4772,Z967,Z967⟩,⟨(R Z1817 u97 97),Z5330,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2680,(R (R Z6074 u41 41) u105 105),Z2680,Z2680⟩,⟨Z3663,(R (R (R Z6925 u41 41) u75 75) u105 105),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3741,(R Z6983 u89 89),(R u65 Z117 65)⟩,⟨Z1005,Z4865,Z1005,Z1005⟩,⟨Z1869,Z5360,Z1869,Z1869⟩,⟨(R u55 Z2843 55),Z6138,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z310,Z3884,(R Z7165 u118 118),Z310⟩,⟨(R u96 Z1232 96),Z4981,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z5560,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3078,(R (R Z6374 u41 41) u105 105),Z3078,Z3078⟩⟩,⟨⟨Z531,Z4239,(R Z7513 u89 89),Z531⟩,⟨(R u96 Z1457 96),Z5082,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2342 u105 105),Z5742,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3320,(R (R Z6603 u41 41) u105 105),Z3320,Z3320⟩⟩,⟨⟨Z742,Z4617,(R (R (R Z7818 u41 41) u105 105) u118 118),Z742⟩,⟨(R u96 Z1643 96),Z5248,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),Z5872,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,Z6791,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3794,(R (R Z7020 u41 41) u105 105),(R Z162 u3 3)⟩,⟨Z1031,Z4922,Z1031,Z1031⟩,⟨(R Z1946 u34 34),Z5386,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2965,(R Z6240 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z345,Z4011,(R Z7364 u75 75),Z345⟩,⟨Z1312,Z5006,Z1312,Z1312⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨(R (R Z3131 u53 53) u57 57),Z6420,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z618,Z4311,(R (R Z7612 u41 41) u105 105),Z618⟩,⟨(R u32 Z1521 32),Z5141,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),Z5784,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R Z6646 u41 41) u105 105),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4703,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5267,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R Z5986 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3555,Z6854,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,Z7073,(R u1 Z195 1)⟩,⟨(R Z1116 u21 21),Z4938,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2004,Z5413,Z2004,Z2004⟩,⟨Z2997,(R Z6284 u75 75),Z2997,Z2997⟩⟩,⟨⟨Z378,Z4107,(R Z7387 u75 75),Z378⟩,⟨Z1374,Z5033,Z1374,Z1374⟩,⟨(R u48 Z2248 48),Z5666,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R Z6500 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z656,Z4411,(R Z7711 u89 89),Z656⟩,⟨(R u96 Z1559 96),Z5189,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),Z5815,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z6686 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z924,Z4743,Z924,Z924⟩,⟨Z1797,Z5302,Z1797,Z1797⟩,⟨Z2664,(R Z6038 u75 75),Z2664,Z2664⟩,⟨Z3618,(R Z6877 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z269,Z3863,(R (R Z7138 u41 41) u105 105),Z269⟩,⟨Z1180,Z4958,Z1180,Z1180⟩,⟨(R u48 Z2041 48),Z5524,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3041,Z6326,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z489 74),Z4187,(R Z7456 u118 118),(R u74 Z489 74)⟩,⟨(R u32 Z1414 32),Z5063,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),Z5702,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3258 u119 119),Z6572,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z697 u10 10),Z4501,(R (R Z7780 u41 41) u105 105),(R Z697 u10 10)⟩,⟨(R u96 Z1601 96),Z5212,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2463 48),Z5849,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3446,(R (R Z6741 u41 41) u105 105),Z3446,Z3446⟩⟩,⟨⟨Z972,Z4776,Z972,Z972⟩,⟨Z1828,Z5337,Z1828,Z1828⟩,⟨Z2754,(R Z6084 u118 118),Z2754,Z2754⟩,⟨Z3670,Z6932,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z6940,(R u1 Z6 1)⟩,⟨(R Z984 u81 81),Z4793,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1846 98),Z5346,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u55 Z2795 55),(R Z6106 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z289,Z3870,Z7146,Z289⟩,⟨(R Z1199 u119 119),Z4969,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),Z5540,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3047,Z6340,Z3047,Z3047⟩⟩,⟨⟨(R u74 Z498 74),Z4205,(R (R Z7468 u41 41) u105 105),(R u74 Z498 74)⟩,⟨(R u32 Z1430 32),Z5069,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2315,Z5711,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6578,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z714 74),Z4535,Z7796,(R u74 Z714 74)⟩,⟨(R u96 Z1606 96),Z5223,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),Z5858,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3455,(R Z6771 u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3761,(R (R Z7002 u41 41) u105 105),(R Z139 u75 75)⟩,⟨Z1017,Z4903,Z1017,Z1017⟩,⟨(R Z1896 u53 53),Z5367,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6148,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z322 u3 3),Z3979,(R Z7311 u75 75),(R Z322 u3 3)⟩,⟨(R u96 Z1242 96),Z4993,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2161 u10 10) u34 34) u41 41),Z5576,(R (R (R Z2161 u10 10) u34 34) u41 41),(R (R (R Z2161 u10 10) u34 34) u41 41)⟩,⟨Z3099,Z6390,Z3099,Z3099⟩⟩,⟨⟨Z565,Z4251,Z7533,Z565⟩,⟨(R Z1488 u21 21),Z5092,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2347 u105 105),Z5749,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3325,Z6620,Z3325,Z3325⟩⟩,⟨⟨Z766,Z4635,(R (R (R Z7825 u41 41) u105 105) u118 118),Z766⟩,⟨(R u96 Z1648 96),Z5255,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2508 113),Z5942,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z6830 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z176,Z3813,Z7036,Z176⟩,⟨Z1039,Z4927,Z1039,Z1039⟩,⟨(R u98 Z1957 98),Z5393,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2978,(R Z6258 u75 75),Z2978,Z2978⟩⟩,⟨⟨(R Z350 u69 69),Z4025,(R (R (R Z7370 u41 41) u75 75) u105 105),(R Z350 u69 69)⟩,⟨(R Z1333 u10 10),Z5016,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2223,Z5624,Z2223,Z2223⟩,⟨(R Z3153 u117 117),Z6426,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z628,Z4359,(R Z7697 u89 89),Z628⟩,⟨(R u32 Z1532 32),Z5146,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),Z5794,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R Z6656 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4715,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1755 98),Z5272,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2628,Z6006,Z2628,Z2628⟩,⟨Z3564,Z6861,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3852,Z7080,(R u1 Z212 1)⟩,⟨(R u85 Z1126 85),Z4943,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2018,Z5453,Z2018,Z2018⟩,⟨Z3009,Z6294,Z3009,Z3009⟩⟩,⟨⟨Z385,Z4123,(R (R Z7404 u41 41) u105 105),Z385⟩,⟨Z1380,Z5043,Z1380,Z1380⟩,⟨(R u48 Z2260 48),Z5679,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,(R (R (R Z6508 u41 41) u89 89) u105 105),Z3207,Z3207⟩⟩,⟨⟨(R Z666 u69 69),Z4455,(R (R (R Z7717 u41 41) u89 89) u105 105),(R Z666 u69 69)⟩,⟨(R u32 Z1574 32),Z5196,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),Z5827,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,Z6713,Z3427,Z3427⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4749,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1808,Z5307,Z1808,Z1808⟩,⟨Z2673,Z6046,Z2673,Z2673⟩,⟨Z3645,Z6893,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3716,(R (R Z6952 u41 41) u105 105),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z989,Z4839,Z989,Z989⟩,⟨Z1853,Z5351,Z1853,Z1853⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6116,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3876,(R (R Z7152 u41 41) u105 105),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1212 32),Z4973,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z5544,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3051,Z6350,Z3051,Z3051⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4215,(R (R Z7473 u41 41) u105 105),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1444 96),Z5073,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2319,Z5724,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6592,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z4575,(R (R Z7801 u41 41) u105 105),Z735⟩,⟨(R u32 Z1627 32),Z5235,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2477 112),Z5863,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z6779,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z154,Z3765,(R (R Z7009 u41 41) u105 105),Z154⟩,⟨Z1023,Z4909,Z1023,Z1023⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5375,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2924 113),Z6160,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z332,Z3991,(R (R Z7327 u75 75) u118 118),Z332⟩,⟨Z1255,Z4997,Z1255,Z1255⟩,⟨(R u98 Z2179 98),Z5583,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3104,Z6398,Z3104,Z3104⟩⟩,⟨⟨Z590,Z4267,(R (R Z7549 u41 41) u105 105),Z590⟩,⟨(R u85 Z1501 85),Z5122,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2351 48),Z5764,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,(R (R Z6632 u41 41) u105 105),Z3331,Z3331⟩⟩,⟨⟨(R Z773 u75 75),Z4659,(R (R Z7832 u41 41) u105 105),(R Z773 u75 75)⟩,⟨(R u96 Z1652 96),Z5260,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5960,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3514,(R Z6836 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z186,Z3820,(R Z7060 u75 75),Z186⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4931,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1974 u118 118),Z5399,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2989,(R (R (R Z6266 u41 41) u75 75) u105 105),Z2989,Z2989⟩⟩,⟨⟨Z357,Z4035,(R (R (R Z7377 u41 41) u75 75) u105 105),Z357⟩,⟨(R u74 Z1353 74),Z5020,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2238 u75 75) u105 105),Z5649,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3158,Z6438,Z3158,Z3158⟩⟩,⟨⟨(R Z644 u9 9),Z4373,(R Z7702 u89 89),(R Z644 u9 9)⟩,⟨(R u96 Z1546 96),Z5156,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),Z5806,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,Z6668,Z3384,Z3384⟩⟩,⟨⟨Z897,Z4727,Z897,Z897⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5280,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2648,Z6018,Z2648,Z2648⟩,⟨Z3591,(R (R Z6866 u41 41) u105 105),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z260,Z3856,(R Z7119 u89 89),Z260⟩,⟨Z1148,Z4947,Z1148,Z1148⟩,⟨(R Z2026 u119 119),Z5466,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6308 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z401,Z4137,(R (R Z7416 u41 41) u105 105),Z401⟩,⟨(R (R Z1407 u75 75) u89 89),Z5055,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2274 112),Z5686,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u55 Z3222 55),(R (R Z6516 u89 89) u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z671,Z4471,(R (R Z7769 u41 41) u105 105),Z671⟩,⟨(R u32 Z1578 32),Z5200,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),Z5833,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3433,Z6725,Z3433,Z3433⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4757,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1813 u97 97),Z5319,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2677,(R Z6058 u89 89),Z2677,Z2677⟩,⟨Z3654,(R Z6917 u75 75),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3733,Z6958,(R u1 Z38 1)⟩,⟨Z996,Z4854,Z996,Z996⟩,⟨(R u98 Z1858 98),Z5357,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6128 u89 89),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z303,Z3880,(R (R Z7157 u41 41) u105 105),Z303⟩,⟨(R u32 Z1219 32),Z4977,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z5548,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3067,Z6366,Z3067,Z3067⟩⟩,⟨⟨Z518,Z4231,Z7493,Z518⟩,⟨(R u96 Z1451 96),Z5077,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2336,Z5733,Z2336,Z2336⟩,⟨Z3317,Z6600,Z3317,Z3317⟩⟩,⟨⟨Z739,Z4607,Z7806,Z739⟩,⟨(R u32 Z1633 32),Z5241,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2481 112),Z5869,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,(R (R Z6786 u41 41) u105 105),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3773,(R (R Z7016 u41 41) u105 105),Z159⟩,⟨Z1028,Z4915,Z1028,Z1028⟩,⟨Z1927,Z5379,Z1927,Z1927⟩,⟨Z2958,(R Z6234 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z336,Z4001,(R (R Z7347 u75 75) u89 89),Z336⟩,⟨(R (R Z1280 u9 9) u57 57),Z5001,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2198,Z5588,Z2198,Z2198⟩,⟨Z3115,Z6414,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z607 74),Z4301,Z7597,(R u74 Z607 74)⟩,⟨(R Z1515 u89 89),Z5133,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2361 48),Z5775,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R (R Z6642 u41 41) u105 105),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4687,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5264,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z5974,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3531,Z6850,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3825,Z7068,(R Z190 u66 66)⟩,⟨Z1095,Z4935,Z1095,Z1095⟩,⟨(R u55 Z1993 55),Z5407,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2994,(R (R Z6274 u75 75) u118 118),Z2994,Z2994⟩⟩,⟨⟨Z374,Z4043,(R (R (R Z7382 u41 41) u75 75) u105 105),Z374⟩,⟨Z1368,Z5030,Z1368,Z1368⟩,⟨Z2242,Z5658,Z2242,Z2242⟩,⟨Z3180,Z6446,Z3180,Z3180⟩⟩,⟨⟨Z650,Z4405,(R (R Z7707 u89 89) u118 118),Z650⟩,⟨(R u96 Z1556 96),Z5184,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2404 48),Z5812,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,(R Z6680 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R Z908 u50 50),Z4737,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5293,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6026,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3615,Z6873,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z265,Z3860,(R (R Z7123 u89 89) u118 118),Z265⟩,⟨(R u55 Z1168 55),Z4951,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨Z3032,(R (R Z6322 u41 41) u105 105),Z3032,Z3032⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4169,(R Z7443 u89 89),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1411 u75 75),Z5060,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2281 112),Z5696,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3249,(R Z6528 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R Z693 u10 10),Z4491,(R (R Z7776 u41 41) u105 105),(R Z693 u10 10)⟩,⟨(R u32 Z1582 32),Z5205,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),Z5837,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,Z6733,Z3439,Z3439⟩⟩,⟨⟨Z968,Z4773,Z968,Z968⟩,⟨Z1818,Z5332,Z1818,Z1818⟩,⟨Z2748,(R (R Z6076 u41 41) u105 105),Z2748,Z2748⟩,⟨Z3665,(R Z6926 u75 75),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3756,(R Z6984 u89 89),(R u65 Z118 65)⟩,⟨Z1010,Z4875,Z1010,Z1010⟩,⟨Z1871,Z5362,Z1871,Z1871⟩,⟨(R u55 Z2844 55),Z6140,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z314,Z3885,(R Z7166 u118 118),Z314⟩,⟨(R u96 Z1235 96),Z4983,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z5563,Z2136,Z2136⟩,⟨Z3080,(R (R Z6376 u41 41) u105 105),Z3080,Z3080⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4241,(R (R (R Z7515 u41 41) u89 89) u105 105),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5083,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2343 u105 105),Z5743,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3321,(R (R Z6604 u41 41) u105 105),Z3321,Z3321⟩⟩,⟨⟨Z743,Z4619,(R (R Z7820 u41 41) u105 105),Z743⟩,⟨(R u96 Z1644 96),Z5250,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),Z5918,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z6797,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3795,(R (R Z7021 u41 41) u105 105),(R Z164 u3 3)⟩,⟨Z1035,Z4923,Z1035,Z1035⟩,⟨(R Z1950 u34 34),Z5388,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6242 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z346,Z4015,(R (R Z7365 u75 75) u118 118),Z346⟩,⟨Z1316,Z5007,Z1316,Z1316⟩,⟨(R Z2210 u41 41),Z5610,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3141,(R (R Z6421 u41 41) u105 105),Z3141,Z3141⟩⟩,⟨⟨Z620,Z4315,(R (R (R Z7613 u41 41) u105 105) u118 118),Z620⟩,⟨(R u32 Z1522 32),Z5142,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),Z5785,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3353,(R (R Z6648 u41 41) u105 105),Z3353,Z3353⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4707,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5268,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),Z5998,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3557,(R (R Z6856 u41 41) u105 105),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,(R (R Z7075 u41 41) u105 105),(R u1 Z199 1)⟩,⟨(R Z1120 u21 21),Z4939,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z2007,Z5414,Z2007,Z2007⟩,⟨Z2998,(R Z6286 u75 75),Z2998,Z2998⟩⟩,⟨⟨Z379,Z4109,Z7398,Z379⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨(R u48 Z2249 48),Z5667,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3190,(R Z6502 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z657,Z4413,(R (R (R Z7712 u41 41) u89 89) u105 105),Z657⟩,⟨(R u96 Z1560 96),Z5192,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),Z5816,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,Z6704,Z3397,Z3397⟩⟩,⟨⟨Z927,Z4745,Z927,Z927⟩,⟨Z1798,Z5303,Z1798,Z1798⟩,⟨Z2668,(R Z6040 u75 75),Z2668,Z2668⟩,⟨Z3619,Z6881,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z270,Z3864,Z7139,Z270⟩,⟨(R u85 Z1185 85),Z4960,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2044 48),Z5526,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3042,Z6328,Z3042,Z3042⟩⟩,⟨⟨(R u74 Z491 74),Z4189,Z7458,(R u74 Z491 74)⟩,⟨(R u32 Z1419 32),Z5064,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,Z5704,Z2295,Z2295⟩,⟨Z3260,(R (R Z6573 u41 41) u105 105),Z3260,Z3260⟩⟩,⟨⟨(R u74 Z702 74),Z4503,(R (R Z7781 u41 41) u105 105),(R u74 Z702 74)⟩,⟨(R u96 Z1602 96),Z5216,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2466 48),Z5852,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3447,Z6742,Z3447,Z3447⟩⟩,⟨⟨Z979,Z4778,Z979,Z979⟩,⟨(R Z1839 u34 34),Z5340,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6090,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3672,Z6933,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z6944,(R u1 Z7 1)⟩,⟨(R Z985 u81 81),Z4795,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1847 98),Z5347,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u55 Z2796 55),(R Z6108 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z293,Z3873,(R Z7147 u118 118),Z293⟩,⟨(R u32 Z1203 32),Z4970,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2053,Z5541,Z2053,Z2053⟩,⟨Z3048,Z6342,Z3048,Z3048⟩⟩,⟨⟨(R u74 Z501 74),Z4207,(R (R (R Z7469 u41 41) u105 105) u118 118),(R u74 Z501 74)⟩,⟨(R u32 Z1431 32),Z5070,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2316 u41 41),Z5712,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6580,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z715 74),Z4547,(R (R Z7797 u41 41) u105 105),(R u74 Z715 74)⟩,⟨(R u96 Z1607 96),Z5224,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),Z5859,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3456,(R (R (R Z6772 u41 41) u75 75) u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7003,Z141⟩,⟨Z1018,Z4904,Z1018,Z1018⟩,⟨(R Z1897 u53 53),Z5368,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2891 u119 119),(R Z6150 u118 118),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z323 u3 3),Z3981,(R (R (R Z7313 u41 41) u75 75) u105 105),(R Z323 u3 3)⟩,⟨(R u96 Z1244 96),Z4994,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5577,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3100,Z6392,Z3100,Z3100⟩⟩,⟨⟨Z573,Z4255,(R (R Z7539 u41 41) u105 105),Z573⟩,⟨Z1489,Z5097,Z1489,Z1489⟩,⟨Z2348,Z5752,Z2348,Z2348⟩,⟨Z3326,Z6622,Z3326,Z3326⟩⟩,⟨⟨Z770,Z4639,(R (R (R Z7826 u41 41) u105 105) u118 118),Z770⟩,⟨(R u96 Z1649 96),Z5257,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2512 113),Z5954,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,(R Z6831 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z177,Z3814,(R Z7053 u75 75),Z177⟩,⟨Z1040,Z4928,Z1040,Z1040⟩,⟨Z1959,Z5394,Z1959,Z1959⟩,⟨Z2984,(R Z6260 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z352 u69 69),Z4027,(R Z7371 u75 75),(R Z352 u69 69)⟩,⟨(R u74 Z1347 74),Z5017,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2232,Z5628,Z2232,Z2232⟩,⟨(R Z3155 u117 117),Z6428,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z634,Z4363,(R (R (R Z7698 u41 41) u89 89) u105 105),Z634⟩,⟨(R u32 Z1533 32),Z5147,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),Z5798,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3376,Z6662,Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4717,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5274,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2645,Z6008,Z2645,Z2645⟩,⟨Z3566,Z6862,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3853,Z7082,Z247⟩,⟨(R u85 Z1127 85),Z4944,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2021,Z5454,Z2021,Z2021⟩,⟨Z3018,Z6296,Z3018,Z3018⟩⟩,⟨⟨Z386,Z4131,Z7405,Z386⟩,⟨Z1385,Z5044,Z1385,Z1385⟩,⟨(R u48 Z2261 48),Z5681,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3208 u118 118),(R Z6510 u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z668 u69 69),Z4457,(R Z7720 u89 89),(R Z668 u69 69)⟩,⟨(R u32 Z1575 32),Z5197,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),Z5830,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3428,Z6722,Z3428,Z3428⟩⟩,⟨⟨Z936,Z4750,Z936,Z936⟩,⟨Z1809,Z5309,Z1809,Z1809⟩,⟨Z2674,Z6047,Z2674,Z2674⟩,⟨Z3647,(R (R Z6894 u41 41) u105 105),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z6954 u118 118),(R u65 Z25 65)⟩,⟨Z990,Z4843,Z990,Z990⟩,⟨Z1854,Z5353,Z1854,Z1854⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6118,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3877,(R (R (R Z7153 u41 41) u105 105) u118 118),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z4974,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z5545,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,(R Z6358 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4221,Z7476,(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1445 96),Z5074,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,Z5727,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6594,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z736,Z4579,(R (R Z7802 u41 41) u105 105),Z736⟩,⟨(R u32 Z1628 32),Z5236,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),Z5864,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,Z6780,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z155,Z3767,Z7010,Z155⟩,⟨Z1024,Z4910,Z1024,Z1024⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5376,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2930 113),Z6164,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z333,Z3993,(R Z7331 u75 75),Z333⟩,⟨(R Z1275 u9 9),Z4998,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5584,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3105,Z6400,Z3105,Z3105⟩⟩,⟨⟨(R Z591 u10 10),Z4275,(R (R Z7550 u41 41) u105 105),(R Z591 u10 10)⟩,⟨(R u85 Z1506 85),Z5127,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2352 48),Z5765,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R (R (R Z6634 u41 41) u105 105) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z774,Z4667,Z7842,Z774⟩,⟨(R u96 Z1653 96),Z5261,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2552 113),(R Z5966 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3515,(R Z6838 u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z187,Z3821,(R (R (R Z7061 u41 41) u75 75) u105 105),Z187⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4932,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z5403,Z1977,Z1977⟩,⟨Z2990,(R (R (R Z6268 u41 41) u75 75) u105 105),Z2990,Z2990⟩⟩,⟨⟨Z359,Z4037,(R (R (R (R Z7378 u41 41) u75 75) u105 105) u118 118),Z359⟩,⟨(R Z1355 u89 89),Z5021,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2239 u75 75) u105 105),Z5652,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3163,Z6440,Z3163,Z3163⟩⟩,⟨⟨Z645,Z4387,(R Z7704 u89 89),Z645⟩,⟨(R u96 Z1547 96),Z5160,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),Z5807,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,Z6670,Z3385,Z3385⟩⟩,⟨⟨(R Z905 u50 50),Z4729,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5283,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6020,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3595,(R (R Z6867 u41 41) u105 105),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z261,Z3857,(R Z7120 u89 89),Z261⟩,⟨(R u55 Z1155 55),Z4948,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2027 u119 119),Z5480,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3026,Z6314,Z3026,Z3026⟩⟩,⟨⟨Z403,Z4143,(R Z7435 u89 89),Z403⟩,⟨(R Z1408 u89 89),Z5056,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2275 112),Z5692,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u55 Z3225 55),(R Z6522 u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z679,Z4475,Z7770,Z679⟩,⟨(R u32 Z1579 32),Z5201,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2435 112),Z5834,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3434,(R Z6726 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4763,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1814 u97 97),Z5327,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2678,(R Z6060 u89 89),Z2678,Z2678⟩,⟨Z3656,(R Z6923 u75 75),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3737,(R (R Z6964 u41 41) u105 105),(R u1 Z41 1)⟩,⟨Z999,Z4860,Z999,Z999⟩,⟨(R u98 Z1859 98),Z5358,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2840,Z6134,Z2840,Z2840⟩⟩,⟨⟨Z308,Z3881,Z7161,Z308⟩,⟨(R u32 Z1221 32),Z4978,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z5557,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,Z6370,Z3075,Z3075⟩⟩,⟨⟨Z519,Z4235,(R (R Z7494 u41 41) u105 105),Z519⟩,⟨(R u96 Z1452 96),Z5078,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2337,Z5738,Z2337,Z2337⟩,⟨Z3318,(R (R Z6601 u41 41) u105 105),Z3318,Z3318⟩⟩,⟨⟨Z740,Z4613,Z7807,Z740⟩,⟨(R u32 Z1635 32),Z5242,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2482 112),Z5870,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,Z6787,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3774,(R (R (R Z7017 u41 41) u105 105) u118 118),Z160⟩,⟨Z1029,Z4916,Z1029,Z1029⟩,⟨Z1934,Z5380,Z1934,Z1934⟩,⟨Z2959,(R Z6236 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z343,Z4003,(R Z7362 u75 75),Z343⟩,⟨Z1307,Z5002,Z1307,Z1307⟩,⟨Z2207,Z5592,Z2207,Z2207⟩,⟨Z3121,Z6416,Z3121,Z3121⟩⟩,⟨⟨Z611,Z4303,(R (R Z7598 u41 41) u105 105),Z611⟩,⟨Z1519,Z5137,Z1519,Z1519⟩,⟨(R u48 Z2362 48),Z5776,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R (R Z6643 u41 41) u105 105),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4693,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5265,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2603 113),Z5978,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3533,(R Z6851 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3827,Z7069,(R Z191 u66 66)⟩,⟨Z1113,Z4936,Z1113,Z1113⟩,⟨(R u55 Z1996 55),Z5408,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2995,(R (R Z6276 u75 75) u118 118),Z2995,Z2995⟩⟩,⟨⟨Z375,Z4047,(R Z7385 u75 75),Z375⟩,⟨Z1371,Z5031,Z1371,Z1371⟩,⟨(R u48 Z2243 48),Z5661,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,Z6448,Z3181,Z3181⟩⟩,⟨⟨Z651,Z4407,(R Z7709 u89 89),Z651⟩,⟨(R u96 Z1557 96),Z5185,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2405 48),Z5813,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,(R Z6682 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z920,Z4739,Z920,Z920⟩,⟨(R (R Z1791 u3 3) u51 51),Z5298,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2660,Z6030,Z2660,Z2660⟩,⟨Z3616,(R Z6875 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z3861,(R Z7126 u89 89),Z267⟩,⟨(R u85 Z1175 85),Z4952,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2032 48),Z5508,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,(R (R Z6323 u41 41) u105 105),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z486 74),Z4175,(R (R Z7454 u41 41) u105 105),(R u74 Z486 74)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5061,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2285 112),Z5697,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3250,(R Z6532 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R Z694 u10 10),Z4497,(R (R (R Z7777 u41 41) u105 105) u118 118),(R Z694 u10 10)⟩,⟨(R u96 Z1599 96),Z5206,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2461 48),Z5843,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3443,Z6739,Z3443,Z3443⟩⟩,⟨⟨Z969,Z4774,Z969,Z969⟩,⟨Z1824,Z5334,Z1824,Z1824⟩,⟨Z2749,Z6078,Z2749,Z2749⟩,⟨Z3666,(R Z6930 u75 75),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3758,(R (R (R Z6985 u41 41) u89 89) u105 105),(R u65 Z126 65)⟩,⟨Z1014,Z4877,Z1014,Z1014⟩,⟨Z1873,Z5363,Z1873,Z1873⟩,⟨Z2866,(R (R Z6142 u41 41) u105 105),Z2866,Z2866⟩⟩,⟨⟨Z316,Z3886,(R (R (R Z7300 u41 41) u75 75) u105 105),Z316⟩,⟨(R u96 Z1236 96),Z4985,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2157 u34 34) u41 41),Z5564,(R (R Z2157 u34 34) u41 41),(R (R Z2157 u34 34) u41 41)⟩,⟨Z3082,Z6378,Z3082,Z3082⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4243,(R (R Z7517 u89 89) u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,Z5084,Z1466,Z1466⟩,⟨(R Z2344 u105 105),Z5744,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3322,Z6606,Z3322,Z3322⟩⟩,⟨⟨Z748,Z4623,(R (R Z7821 u41 41) u105 105),Z748⟩,⟨(R u96 Z1645 96),Z5252,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R (R Z5926 u41 41) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,(R (R Z6799 u41 41) u105 105),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z172,Z3799,Z7024,Z172⟩,⟨Z1036,Z4924,Z1036,Z1036⟩,⟨(R u98 Z1951 98),Z5389,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6244 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4017,(R Z7367 u75 75),(R Z347 u69 69)⟩,⟨(R Z1328 u10 10),Z5013,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2212 u41 41),Z5611,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3147,(R (R Z6422 u41 41) u105 105),Z3147,Z3147⟩⟩,⟨⟨Z621,Z4331,(R (R Z7615 u41 41) u105 105),Z621⟩,⟨(R u32 Z1523 32),Z5143,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),Z5786,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,(R (R Z6650 u41 41) u105 105),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4709,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1749 98),Z5269,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2616 113),Z6000,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3559,Z6857,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3842,Z7076,(R u1 Z201 1)⟩,⟨Z1121,Z4940,Z1121,Z1121⟩,⟨Z2010,Z5415,Z2010,Z2010⟩,⟨Z2999,(R Z6288 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z380,Z4111,(R Z7400 u89 89),Z380⟩,⟨Z1376,Z5035,Z1376,Z1376⟩,⟨(R u48 Z2254 48),Z5668,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3194,(R (R (R Z6505 u41 41) u89 89) u105 105),Z3194,Z3194⟩⟩,⟨⟨Z660,Z4415,(R (R (R (R Z7713 u41 41) u89 89) u105 105) u118 118),Z660⟩,⟨(R u96 Z1561 96),Z5193,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),Z5824,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,Z6708,Z3399,Z3399⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4746,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1799,Z5304,Z1799,Z1799⟩,⟨Z2670,Z6042,Z2670,Z2670⟩,⟨Z3620,Z6883,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z272,Z3866,(R Z7140 u118 118),Z272⟩,⟨(R u85 Z1186 85),Z4966,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2045 48),Z5529,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3043,(R Z6330 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R u74 Z492 74),Z4191,Z7460,(R u74 Z492 74)⟩,⟨(R u32 Z1420 32),Z5066,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2303,Z5706,Z2303,Z2303⟩,⟨(R Z3261 u119 119),(R (R Z6574 u41 41) u105 105),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u74 Z703 74),Z4507,Z7784,(R u74 Z703 74)⟩,⟨(R u96 Z1603 96),Z5217,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2467 48),Z5855,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3451,(R Z6743 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z980,Z4779,Z980,Z980⟩,⟨Z1843,Z5342,Z1843,Z1843⟩,⟨(R (R Z2756 u50 50) u53 53),Z6092,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3675,(R Z6935 u89 89),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z6946,(R u1 Z13 1)⟩,⟨(R Z986 u81 81),Z4814,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1848 98),Z5348,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u55 Z2797 55),Z6110,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3874,Z7149,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1209 32),Z4971,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z5542,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3049,Z6344,Z3049,Z3049⟩⟩,⟨⟨(R u74 Z504 74),Z4211,(R (R Z7471 u41 41) u105 105),(R u74 Z504 74)⟩,⟨(R u32 Z1432 32),Z5071,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2317 u41 41),Z5714,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6582 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z721,Z4563,(R (R (R Z7798 u41 41) u105 105) u118 118),Z721⟩,⟨(R u96 Z1608 96),Z5225,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),Z5861,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,(R Z6773 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3763,(R Z7004 u118 118),Z152⟩,⟨Z1019,Z4905,Z1019,Z1019⟩,⟨Z1899,Z5373,Z1899,Z1899⟩,⟨(R Z2892 u118 118),(R Z6152 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3983,(R (R (R Z7325 u41 41) u75 75) u105 105),(R Z326 u3 3)⟩,⟨(R u96 Z1245 96),Z4995,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2176 98),Z5581,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3101,Z6394,Z3101,Z3101⟩⟩,⟨⟨Z574,Z4257,(R (R Z7546 u41 41) u105 105),Z574⟩,⟨(R Z1490 u21 21),Z5101,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2349 48),Z5759,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,Z6628,Z3327,Z3327⟩⟩,⟨⟨(R Z771 u75 75),Z4643,(R (R Z7830 u41 41) u105 105),(R Z771 u75 75)⟩,⟨(R u96 Z1650 96),Z5258,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z5956,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3510,(R (R (R Z6832 u41 41) u89 89) u105 105),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z184,Z3816,(R (R Z7057 u75 75) u89 89),Z184⟩,⟨Z1041,Z4929,Z1041,Z1041⟩,⟨(R u98 Z1963 98),Z5396,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2985,(R Z6262 u75 75),Z2985,Z2985⟩⟩,⟨⟨Z353,Z4031,(R Z7374 u75 75),Z353⟩,⟨(R u74 Z1349 74),Z5018,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2236 u105 105),Z5647,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3156 u117 117),(R Z6430 u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z4367,(R Z7699 u89 89),(R Z639 u9 9)⟩,⟨(R u32 Z1534 32),Z5152,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),Z5801,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,Z6664,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4719,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5275,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2646,(R Z6010 u118 118),Z2646,Z2646⟩,⟨Z3572,(R (R Z6863 u41 41) u105 105),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z249,Z3854,(R (R Z7088 u41 41) u105 105),Z249⟩,⟨(R u85 Z1129 85),Z4945,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2024 u119 119),Z5459,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6298,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z392,Z4133,Z7409,Z392⟩,⟨Z1395,Z5046,Z1395,Z1395⟩,⟨(R u112 Z2269 112),Z5683,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3210 u118 118),(R Z6512 u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z669 u69 69),Z4459,(R Z7722 u89 89),(R Z669 u69 69)⟩,⟨(R u32 Z1576 32),Z5198,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),Z5831,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3430,Z6723,Z3430,Z3430⟩⟩,⟨⟨(R Z957 u3 3),Z4751,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1810,Z5312,Z1810,Z1810⟩,⟨Z2675,Z6048,Z2675,Z2675⟩,⟨Z3649,Z6895,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3722,Z6956,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z992,Z4846,Z992,Z992⟩,⟨(R u98 Z1856 98),Z5355,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6120,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z299 u66 66),Z3878,(R (R Z7155 u41 41) u105 105),(R Z299 u66 66)⟩,⟨(R u32 Z1216 32),Z4975,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z5546,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3054,(R Z6359 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4227,Z7477,(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1446 96),Z5075,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2330,Z5730,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6596,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z737,Z4583,(R Z7803 u118 118),Z737⟩,⟨(R u32 Z1629 32),Z5237,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),Z5865,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,(R Z6782 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z156,Z3769,(R Z7011 u118 118),Z156⟩,⟨Z1025,Z4911,Z1025,Z1025⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5377,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2942 u89 89) u105 105),Z6166,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z334,Z3995,(R (R Z7345 u75 75) u89 89),Z334⟩,⟨(R (R Z1278 u9 9) u57 57),Z4999,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5585,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3108,(R Z6406 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z605 74),Z4291,(R (R Z7551 u41 41) u105 105),(R u74 Z605 74)⟩,⟨(R u85 Z1507 85),Z5128,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2359 48),Z5771,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R (R (R Z6636 u41 41) u105 105) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z775 u75 75),Z4675,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1654 96),Z5262,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z5968 u75 75),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3528,Z6848,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3823,(R Z7062 u75 75),(R Z188 u66 66)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4933,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1989 55),Z5404,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2991,(R Z6270 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z360,Z4039,(R (R (R Z7380 u41 41) u75 75) u105 105),Z360⟩,⟨Z1360,Z5028,Z1360,Z1360⟩,⟨(R Z2240 u75 75),Z5653,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3175,Z6442,Z3175,Z3175⟩⟩,⟨⟨Z647,Z4389,(R (R (R Z7705 u41 41) u89 89) u105 105),Z647⟩,⟨(R u96 Z1548 96),Z5164,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2401,Z5808,Z2401,Z2401⟩,⟨Z3388,Z6672,Z3388,Z3388⟩⟩,⟨⟨(R Z906 u50 50),Z4731,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1765,Z5284,Z1765,Z1765⟩,⟨(R (R Z2650 u50 50) u51 51),Z6022,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3613,(R (R Z6868 u41 41) u105 105),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z262,Z3858,(R (R (R Z7121 u41 41) u89 89) u105 105),Z262⟩,⟨(R u55 Z1166 55),Z4949,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z2028 u119 119),Z5482,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3028,Z6318,Z3028,Z3028⟩⟩,⟨⟨Z404,Z4155,(R (R (R Z7437 u41 41) u89 89) u105 105),Z404⟩,⟨(R (R Z1409 u75 75) u89 89),Z5057,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2279 112),Z5694,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u55 Z3228 55),(R Z6524 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z680,Z4483,Z7773,Z680⟩,⟨(R u32 Z1580 32),Z5202,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),Z5835,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3436,Z6728,Z3436,Z3436⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4771,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1815 u97 97),Z5328,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2679,Z6070,Z2679,Z2679⟩,⟨Z3660,(R Z6924 u75 75),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3739,Z6970,(R u65 Z115 65)⟩,⟨Z1001,Z4862,Z1001,Z1001⟩,⟨(R u98 Z1860 98),Z5359,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u55 Z2841 55),Z6136,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z309,Z3883,Z7162,Z309⟩,⟨(R u96 Z1229 96),Z4979,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z5558,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3077,Z6372,Z3077,Z3077⟩⟩,⟨⟨Z522,Z4237,Z7499,Z522⟩,⟨(R u96 Z1456 96),Z5080,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2341,Z5741,Z2341,Z2341⟩,⟨Z3319,(R (R Z6602 u41 41) u105 105),Z3319,Z3319⟩⟩,⟨⟨Z741,Z4615,Z7817,Z741⟩,⟨(R u32 Z1642 32),Z5247,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),Z5871,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,Z6790,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3793,(R (R Z7019 u41 41) u105 105),Z161⟩,⟨Z1030,Z4921,Z1030,Z1030⟩,⟨Z1944,Z5381,Z1944,Z1944⟩,⟨Z2962,(R Z6238 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z344,Z4009,(R (R (R Z7363 u41 41) u75 75) u105 105),Z344⟩,⟨Z1309,Z5004,Z1309,Z1309⟩,⟨Z2208,Z5597,Z2208,Z2208⟩,⟨(R (R Z3130 u53 53) u57 57),Z6418,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z616 u75 75),Z4307,(R (R Z7605 u41 41) u105 105),(R Z616 u75 75)⟩,⟨(R u32 Z1520 32),Z5138,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),Z5778,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R (R Z6644 u41 41) u105 105),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4695,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5266,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2604 113),Z5980,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3553,Z6853,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3828,(R Z7071 u89 89),(R Z193 u66 66)⟩,⟨Z1114,Z4937,Z1114,Z1114⟩,⟨Z1999,Z5412,Z1999,Z1999⟩,⟨Z2996,(R Z6282 u75 75),Z2996,Z2996⟩⟩,⟨⟨Z377,Z4065,(R Z7386 u75 75),Z377⟩,⟨Z1372,Z5032,Z1372,Z1372⟩,⟨(R u48 Z2247 48),Z5665,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R Z6498 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z654,Z4409,(R Z7710 u89 89),Z654⟩,⟨(R u96 Z1558 96),Z5186,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2407 48),Z5814,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z6684 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z922,Z4741,Z922,Z922⟩,⟨Z1796,Z5299,Z1796,Z1796⟩,⟨Z2662,Z6032,Z2662,Z2662⟩,⟨Z3617,(R Z6876 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z268,Z3862,Z7137,Z268⟩,⟨(R u85 Z1177 85),Z4956,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),Z5511,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3037,(R (R Z6324 u41 41) u105 105),Z3037,Z3037⟩⟩,⟨⟨(R u74 Z488 74),Z4179,Z7455,(R u74 Z488 74)⟩,⟨Z1413,Z5062,Z1413,Z1413⟩,⟨(R u112 Z2286 112),Z5700,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3253,Z6570,Z3253,Z3253⟩⟩,⟨⟨Z695,Z4499,(R (R Z7779 u41 41) u105 105),Z695⟩,⟨(R u96 Z1600 96),Z5211,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),Z5848,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3445,Z6740,Z3445,Z3445⟩⟩,⟨⟨Z970,Z4775,Z970,Z970⟩,⟨Z1825,Z5336,Z1825,Z1825⟩,⟨Z2750,Z6080,Z2750,Z2750⟩,⟨Z3668,(R Z6931 u75 75),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3759,(R Z6991 u89 89),(R u65 Z127 65)⟩,⟨Z1015,Z4900,Z1015,Z1015⟩,⟨(R Z1892 u53 53),Z5365,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6144 u41 41) u105 105),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z320,Z3975,(R Z7301 u75 75),Z320⟩,⟨(R u96 Z1238 96),Z4991,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2158 u10 10) u34 34) u41 41),Z5573,(R (R (R Z2158 u10 10) u34 34) u41 41),(R (R (R Z2158 u10 10) u34 34) u41 41)⟩,⟨Z3086,Z6380,Z3086,Z3086⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4245,Z7531,(R (R Z536 u3 3) u9 9)⟩,⟨Z1472,Z5085,Z1472,Z1472⟩,⟨Z2345,Z5745,Z2345,Z2345⟩,⟨Z3323,Z6608,Z3323,Z3323⟩⟩,⟨⟨Z749,Z4627,(R (R Z7822 u41 41) u105 105),Z749⟩,⟨(R u96 Z1646 96),Z5253,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z5930,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3501,(R (R Z6811 u41 41) u105 105),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z174,Z3800,Z7026,Z174⟩,⟨Z1037,Z4925,Z1037,Z1037⟩,⟨Z1954,Z5390,Z1954,Z1954⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6250 u75 75) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u69 69),Z4019,(R Z7368 u75 75),(R Z348 u69 69)⟩,⟨Z1329,Z5014,Z1329,Z1329⟩,⟨Z2214,Z5612,Z2214,Z2214⟩,⟨Z3150,(R (R Z6423 u41 41) u105 105),Z3150,Z3150⟩⟩,⟨⟨Z622,Z4335,(R (R Z7616 u41 41) u105 105),Z622⟩,⟨(R u32 Z1530 32),Z5144,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),Z5787,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,(R (R Z6652 u41 41) u105 105),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4711,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1750 98),Z5270,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2617 113),(R (R Z6002 u41 41) u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3560,(R Z6858 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3847,(R Z7077 u118 118),(R u1 Z205 1)⟩,⟨(R u85 Z1122 85),Z4941,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2014,Z5416,Z2014,Z2014⟩,⟨Z3005,(R Z6290 u75 75),Z3005,Z3005⟩⟩,⟨⟨Z382,Z4115,Z7402,Z382⟩,⟨Z1377,Z5036,Z1377,Z1377⟩,⟨(R u48 Z2255 48),Z5669,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3205 u118 118),(R (R (R Z6506 u41 41) u89 89) u105 105),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z663,Z4417,(R (R (R Z7715 u41 41) u89 89) u105 105),Z663⟩,⟨Z1572,Z5194,Z1572,Z1572⟩,⟨(R u112 Z2428 112),Z5825,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,Z6710,Z3424,Z3424⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4747,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1800,Z5305,Z1800,Z1800⟩,⟨Z2671,Z6043,Z2671,Z2671⟩,⟨Z3642,Z6886,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z287,Z3868,Z7142,Z287⟩,⟨(R u85 Z1188 85),Z4967,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2047 48),Z5531,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3045,(R Z6332 u118 118),Z3045,Z3045⟩⟩,⟨⟨(R u74 Z495 74),Z4197,(R (R Z7461 u41 41) u105 105),(R u74 Z495 74)⟩,⟨(R u32 Z1425 32),Z5067,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2304,Z5707,Z2304,Z2304⟩,⟨(R Z3262 u119 119),(R (R Z6575 u41 41) u105 105),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u74 Z704 74),Z4509,(R Z7788 u118 118),(R u74 Z704 74)⟩,⟨(R u96 Z1604 96),Z5221,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),Z5856,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,Z6745,Z3452,Z3452⟩⟩,⟨⟨Z981,Z4786,Z981,Z981⟩,⟨(R Z1844 u34 34),Z5344,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6094,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3677,Z6937,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38163 ok38163)
