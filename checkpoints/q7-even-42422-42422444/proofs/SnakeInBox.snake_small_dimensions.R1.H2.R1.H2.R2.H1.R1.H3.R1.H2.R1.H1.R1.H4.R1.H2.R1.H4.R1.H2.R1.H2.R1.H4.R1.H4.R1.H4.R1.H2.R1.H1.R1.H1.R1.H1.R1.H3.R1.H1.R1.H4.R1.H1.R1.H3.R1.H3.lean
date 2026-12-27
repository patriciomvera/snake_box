import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s15421 : Store4 := (node (node (node (node (node (node (lf 172045) (lf 2550317070) (lf 172045) (lf 172045)) (lf 128656686547147) (lf 68727731871803) (lf 7896134300734210031662)) (node (node (lf 52231030431767) (lf 1062957271447273494) (lf 52231030431767) (lf 52231030431767)) (lf 102762974726248130400518164) (lf 3391789) (lf 9371927886321861476428)) (node (lf 12752126127) (lf 17114587351) (lf 7600761203478323494936) (lf 141302814277652)) (node (lf 8389107741) (lf 7583948847) (lf 9372026940224896368670) (lf 1157559258746617938))) (node (node (node (lf 42333143965709) (lf 137447141064718) (lf 42333143965709) (lf 42333143965709)) (lf 130305886822541) (lf 114852675792889672658419804) (lf 9371765743541136310324)) (node (node (lf 3557105701) (lf 882795691481907236) (lf 3557105701) (lf 3557105701)) (lf 122060287959250) (lf 3359067) (lf 9150666042126304673878)) (node (lf 1482805) (lf 1990887) (lf 7895990173451506008088) (lf 90162503909409)) (node (lf 17114325179) (lf 16846332147) (lf 9371846801737359360040) (lf 76969169502220))) (node (node (node (lf 1946361877) (lf 1125990074983677972) (lf 1946361877) (lf 1946361877)) (lf 5436465225) (lf 2105473) (lf 9150666024534118629430)) (node (node (lf 12416524453) (lf 9224434976534976888868) (lf 12416524453) (lf 12416524453)) (lf 67626072694859) (lf 3375485) (lf 88520081391628)) (node (lf 65424633258007) (lf 128108608430249) (lf 9372026936926361485336) (lf 141303753916454)) (node (lf 5167980613) (lf 1117027414004367540) (lf 7600842279266732589100) (lf 6051225687487578062860))) (node (node (node (lf 50031738724379) (lf 90162503909398) (lf 50031738724379) (lf 50031738724379)) (lf 49483795300435) (lf 3457297) (lf 9298276008120105762874)) (node (node (lf 130303739076749) (lf 127550328717350) (lf 130303739076749) (lf 130303739076749)) (lf 8389369947) (lf 6198817656675055681552) (lf 10804838414)) (node (lf 16711622837) (lf 62129722466349) (lf 8855401011470265925660) (lf 1157562556342026308)) (node (lf 128107132035269) (lf 9372063017957968232630) (lf 9371765740242601426990) (lf 1044912086343532556)))) (node (node (node (node (lf 565269) (lf 84667093172238) (lf 565269) (lf 565269)) (lf 59928551710789) (lf 140204578660539) (lf 9371873826633658515502)) (node (node (lf 999903581619609754) (lf 84665751093274) (lf 999903581619609754) (lf 999903581619609754)) (lf 118761551708356) (lf 3391803) (lf 9372081008709192351820)) (node (lf 3288670225) (lf 761937) (lf 6420178589958019465240) (lf 17247551510)) (node (lf 12685058221) (lf 8456355886) (lf 7600842277067709333544) (lf 1157559260223012968))) (node (node (node (lf 112711552966797) (lf 135247849242644) (lf 112711552966797) (lf 112711552966797)) (lf 1062963875027648652) (lf 1153060609606975676) (lf 8855419039062914973748)) (node (node (lf 11544101029) (lf 1044925280483164196) (lf 11544101029) (lf 11544101029)) (lf 5973401625) (lf 3473761) (lf 9298239996915272777818)) (node (lf 64324987412501) (lf 16510681319) (lf 8855256894083166552088) (lf 1157552658589745188)) (node (lf 1564849) (lf 16846315731) (lf 8855364989270316662824) (lf 1044912086343335948))) (node (node (node (lf 30238650343447) (lf 111055640772628) (lf 30238650343447) (lf 30238650343447)) (lf 7583965257) (lf 2105599) (lf 9372080996614564446262)) (node (node (lf 3892690988) (lf 129749620244518) (lf 3892690988) (lf 3892690988)) (lf 138003676356819) (lf 3506557) (lf 738678858970333196)) (node (lf 135252682408119) (lf 1117024664621465800) (lf 7600770212876601507868) (lf 141300800766002)) (node (lf 13691846853) (lf 69827109511255) (lf 9371765739143089799212) (lf 7231862344203410636812))) (node (node (node (lf 119859250970779) (lf 909817289648668694) (lf 119859250970779) (lf 119859250970779)) (lf 120410953392339) (lf 3424537) (lf 9371864833728054919240)) (node (node (lf 8707709976289488437388) (lf 137447141326886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8389369885) (lf 7822203192758487072784) (lf 141300398063630)) (node (lf 8254873651) (lf 61579966644268) (lf 9372080982320913285148) (lf 141303082745926)) (node (lf 15638012101) (lf 66528440393833) (lf 8043618181331607306286) (lf 1062926485121548300)))) (node (node (node (node (lf 1646761) (lf 90164651393038) (lf 1646761) (lf 1646761)) (lf 100344827939109294114897932) (lf 9372081034555501002938) (lf 9371909855430677545006)) (node (node (lf 270361) (lf 90163309232164) (lf 270361) (lf 270361)) (lf 1761367) (lf 3506497) (lf 9371909873022863589454)) (node (lf 11879686289) (lf 2105567) (lf 8855148807692109463576) (lf 1157532866709061658)) (node (lf 1564735) (lf 7584161841) (lf 7896026211044618059816) (lf 1157560360003092588))) (node (node (node (lf 25840603766799) (lf 90162503909396) (lf 25840603766799) (lf 25840603766799)) (lf 5302214671) (lf 8523833463) (lf 9371864823832450269238)) (node (node (lf 29689901285415) (lf 7453367401470543560740) (lf 29689901285415) (lf 29689901285415)) (lf 8120901657) (lf 3408241) (lf 9298276037806919712880)) (node (lf 1098981675520925860) (lf 62129453998121) (lf 7896134288639582126104) (lf 17247387686)) (node (lf 2105533) (lf 66528305913909) (lf 9298122875837170237480) (lf 738667307118788620))) (node (node (node (lf 47282624118807) (lf 134148203528212) (lf 47282624118807) (lf 47282624118807)) (lf 14027448521) (lf 3416479) (lf 8855392020763685584954)) (node (node (lf 1417261) (lf 909834881834975270) (lf 1417261) (lf 1417261)) (lf 138003407855819) (lf 3441023) (lf 88520081850380)) (node (lf 3825655849) (lf 1117024664621220008) (lf 9297942725255005323292) (lf 141303619682354)) (node (lf 47284235075655) (lf 69277286588502) (lf 9371873825534146887724) (lf 8707601870102859120652))) (node (node (node (lf 85837127663781805736280076) (lf 1107975676205760534) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 133055538430163) (lf 3473693) (lf 8855419050058031251528)) (node (node (lf 3154436111) (lf 1098989367538040870) (lf 3154436111) (lf 3154436111)) (lf 6376054863) (lf 9371864802941729341456) (lf 141302814277646)) (node (lf 138001528610971) (lf 139104127393965) (lf 7822203200455068467230) (lf 1157540566511796298)) (node (lf 6040420427) (lf 113643749955257345633878072) (lf 9371783754641110941742) (lf 1062926485121712140)))) (node (node (node (node (lf 109962438312080) (lf 4697931790) (lf 109962438312080) (lf 109962438312080)) (lf 112713566560397) (lf 2072701) (lf 9298239972726016966702)) (node (node (lf 1319065) (lf 945846087204519972) (lf 1319065) (lf 1319065)) (lf 47834326425623) (lf 3539273) (lf 9372062995410194464846)) (node (lf 31889461510195) (lf 2105553) (lf 9297915701458217795608) (lf 1157552657918656538)) (node (lf 8523341855) (lf 1153054011597586608) (lf 9297996775047603634216) (lf 1157562559697469558))) (node (node (node (lf 82209907429036952849072140) (lf 909817289648668692) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 122059751022794) (lf 140204578889919) (lf 7896161326730020814902)) (node (node (lf 1384489) (lf 1062939679261245476) (lf 1384489) (lf 1384489)) (lf 14564368537) (lf 3424633) (lf 141300398063649)) (node (lf 31339772796967) (lf 61579698176040) (lf 9371900836136794882072) (lf 141301337702438)) (node (lf 2105505) (lf 68177573347380) (lf 9298140890235679752232) (lf 1044912086343385100))) (node (node (node (lf 118759605141657) (lf 107756837699604) (lf 118759605141657) (lf 118759605141657)) (lf 14027432081) (lf 3547567) (lf 9150566947541339553850)) (node (node (lf 7315234829) (lf 1098986069003108390) (lf 7315234829) (lf 7315234829)) (lf 1126021967331868874) (lf 7600743184681767469072) (lf 1157562552583929868)) (node (lf 8120639529) (lf 137454793089226) (lf 9371783744745506291740) (lf 1157536168062566468)) (node (lf 1646665) (lf 140204310323415) (lf 6863008546213539004462) (lf 882782497342275596))) (node (node (node (lf 103364831715468) (lf 111055640772630) (lf 103364831715468) (lf 103364831715468)) (lf 46734814781461) (lf 3408169) (lf 9371873843126332932172)) (node (node (lf 3154436111) (lf 1062964968028782630) (lf 3154436111) (lf 3154436111)) (lf 14967070935) (lf 9372026932528314974224) (lf 10804707348)) (node (lf 4094124085) (lf 1135037413930401964) (lf 9371765731446508404766) (lf 1157560357721391178)) (node (lf 129207314784459) (lf 9445854497302006923448) (lf 9371846805035894243374) (lf 90162369560590))))) (node (node (node (node (node (lf 303117) (lf 107756703105038) (lf 303117) (lf 303117)) (lf 128657491853515) (lf 69827243499579) (lf 8855364992568851546158)) (node (node (lf 86441664369572614550798358) (lf 738675003834531866) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 119311307530437) (lf 3391797) (lf 9150666036628746534988)) (node (lf 12752126127) (lf 14967038111) (lf 7895909108658213191704) (lf 141303082745876)) (node (lf 12685107381) (lf 8523472943) (lf 6862972514117985091624) (lf 1157560358258262098))) (node (node (node (lf 42334217805837) (lf 90162369576980) (lf 42334217805837) (lf 42334217805837)) (lf 1062963875027697860) (lf 114852675792889672658288700) (lf 9150422829054728552500)) (node (node (lf 3557138469) (lf 90164651507748) (lf 3557138469) (lf 3557138469)) (lf 1108007568621101266) (lf 3375457) (lf 9298239994716249522262)) (node (lf 31339638579221) (lf 1990891) (lf 8855220865286147522584) (lf 90168610832420)) (node (lf 17114325167) (lf 16443662547) (lf 9371864816135868874792) (lf 76970511679500))) (node (node (node (lf 29139004497941) (lf 3355754516) (lf 29139004497941) (lf 29139004497941)) (lf 7583965263) (lf 1056895) (lf 9372026953419035902006)) (node (node (lf 15637749925) (lf 107756703334438) (lf 15637749925) (lf 15637749925)) (lf 67626072694811) (lf 3391869) (lf 76974471102476)) (node (lf 65424633159703) (lf 136905372803273) (lf 9372080980121890029592) (lf 141304022384678)) (node (lf 5704851525) (lf 1135041812513849524) (lf 8855220876281263800364) (lf 693631310979350540))) (node (node (node (lf 120409073885339) (lf 90163309215766) (lf 120409073885339) (lf 120409073885339)) (lf 5772050515) (lf 3490065) (lf 9372062984415078187066)) (node (node (lf 846773498580074636) (lf 129749620408358) (lf 846773498580074636) (lf 846773498580074636)) (lf 8389369941) (lf 7600770206279531741200) (lf 17247289358)) (node (lf 16711622809) (lf 68726792233005) (lf 8855419025868775440412) (lf 141300800766022)) (node (lf 14027399365) (lf 9150697582724241866934) (lf 7379535394676855488558) (lf 1125976880844161036)))) (node (node (node (node (lf 565285) (lf 909811792090447886) (lf 565285) (lf 565285)) (lf 59928551710733) (lf 138004481663163) (lf 7896161322331974303790)) (node (node (lf 122058542678175) (lf 882790193923670042) (lf 122058542678175) (lf 122058542678175)) (lf 134154915848402) (lf 3408193) (lf 7896161339924160348238)) (node (lf 7583703081) (lf 106390194915959185433296928) (lf 7600770210677578252312) (lf 141302814277654)) (node (lf 16980091061) (lf 1974385) (lf 7822203205952626606120) (lf 1157560359734657128))) (node (node (node (lf 94568470151309) (lf 738675003700232212) (lf 94568470151309) (lf 94568470151309)) (lf 1695823) (lf 1153060609606910140) (lf 9372026952319524274228)) (node (node (lf 12080971941) (lf 1062939679261081636) (lf 12080971941) (lf 12080971941)) (lf 8120901717) (lf 3490145) (lf 9372026973210245202010)) (node (lf 93091568025198314593337380) (lf 1908841) (lf 9297978751853001097240) (lf 1157554857613033508)) (node (lf 1564833) (lf 2007157) (lf 9150512894450206359592) (lf 1062926485121253388))) (node (node (node (lf 47830836387863) (lf 115454224154644) (lf 47830836387863) (lf 47830836387863)) (lf 5436416017) (lf 2105597) (lf 9371864826031473524794)) (node (node (lf 376876) (lf 134148203626534) (lf 376876) (lf 376876)) (lf 122610245066907) (lf 3359103) (lf 1157515273583230988)) (node (lf 135252682408119) (lf 1117024664621465768) (lf 7895918118056491204636) (lf 141301337702450)) (node (lf 14228717765) (lf 69827109511223) (lf 9371783753541599313964) (lf 738667309400621068))) (node (node (node (lf 1286173) (lf 1044925280483049494) (lf 1286173) (lf 1286173)) (lf 133605361361107) (lf 3490073) (lf 8855365006862502707272)) (node (node (lf 3288719399) (lf 945866977925742630) (lf 3288719399) (lf 3288719399)) (lf 1826911) (lf 8855220860888101011472) (lf 17247551502)) (node (lf 8254873627) (lf 68177036410924) (lf 6715371534432717832222) (lf 141303619682374)) (node (lf 1044953874766045380) (lf 66528440295481) (lf 8855274920576303972398) (lf 1107962482066341900)))) (node (node (node (node (lf 13490135185) (lf 1125990074983677966) (lf 13490135185) (lf 13490135185)) (lf 114912724082885) (lf 9372081034554964132026) (lf 9298140893534214635566)) (node (node (lf 270353) (lf 882795691481808932) (lf 270353) (lf 270353)) (lf 48934106587207) (lf 3522881) (lf 9150666037728258162766)) (node (lf 16174686381) (lf 1826977) (lf 9297870665461944008728) (lf 141297579507738)) (node (lf 4228341815) (lf 62129722695729) (lf 9297978760649094119464) (lf 1157562559026380908))) (node (node (node (lf 43432789811215) (lf 90163309215764) (lf 43432789811215) (lf 43432789811215)) (lf 6375989319) (lf 8523800639) (lf 7896134305132256542774)) (node (node (lf 3087335463) (lf 7748515306650433257508) (lf 3087335463) (lf 3087335463)) (lf 14564384981) (lf 3441009) (lf 9372063014101892137072)) (node (lf 134153036562613) (lf 66527500509225) (lf 8855364980474223640600) (lf 141300398063654)) (node (lf 2105529) (lf 68727329169461) (lf 9371909852132142661672) (lf 76968364245004))) (node (node (node (lf 84628054252200188107210772) (lf 135247849373716) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16174948559) (lf 3449251) (lf 9371900854828492554298)) (node (node (lf 7315267629) (lf 945863679390810150) (lf 7315267629) (lf 7315267629)) (lf 120410684874907) (lf 3506559) (lf 1157536164304470028)) (node (lf 3825655833) (lf 16846266603) (lf 9371729701549977747484) (lf 141303753916466)) (node (lf 5235081287) (lf 140204444672231) (lf 8855419034664868462636) (lf 9002749775282748817420))) (node (node (node (lf 85837127663781805736230924) (lf 1125990074983677974) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 133055538446547) (lf 3490077) (lf 9298239987019668127816)) (node (node (lf 385063) (lf 1107996566926999590) (lf 385063) (lf 385063)) (lf 8523604055) (lf 7822347307946563190800) (lf 141303082745870)) (node (lf 104466222637210) (lf 1135039063399416012) (lf 8855220868584682405918) (lf 1157552661139882058)) (node (lf 6040436811) (lf 136905775554793) (lf 7600959373956556062766) (lf 8707809035685718540300)))) (node (node (node (node (lf 1155085) (lf 111055640772622) (lf 1155085) (lf 1155085)) (lf 130305886871693) (lf 68727732084845) (lf 9372026949020989390894)) (node (node (lf 1319057) (lf 1098968476816818212) (lf 1319057) (lf 1319057)) (lf 65426781003799) (lf 3391821) (lf 9372081009808703979598)) (node (lf 3624304691) (lf 1712289) (lf 9371702677753190219800) (lf 1157554856941944858)) (node (lf 12819325111) (lf 1153054011597390000) (lf 9371783751342576058408) (lf 76967156236300))) (node (node (node (lf 10035389090458612408334) (lf 945846087204503572) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 122059751022794) (lf 140204578693311) (lf 9371900852629469298742)) (node (node (lf 57727112241189) (lf 1125990074983956516) (lf 57727112241189) (lf 57727112241189)) (lf 16711885001) (lf 3449251) (lf 141300800765985)) (node (lf 34638307680295) (lf 136905372803303) (lf 8855401009271242670104) (lf 141302814277670)) (node (lf 9445588753034933305504) (lf 139104664330421) (lf 9371927866530652176424) (lf 1062926485121302540))) (node (node (node (lf 1269787) (lf 945863679390810132) (lf 1269787) (lf 1269787)) (lf 16174948553) (lf 3383707) (lf 9150666026733141884986)) (node (node (lf 90673421238059478307602444) (lf 1107993268392067110) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 999919527894007962) (lf 5829873768000938803216) (lf 10804690958)) (node (lf 8120639513) (lf 1941613) (lf 9371864809538799108124) (lf 1157554859760517188)) (node (lf 57729259987013) (lf 135805189939383) (lf 7600878309163263246382) (lf 76970511876108))) (node (node (node (lf 17044242358287) (lf 127550328455190) (lf 17044242358287) (lf 17044242358287)) (lf 64327135158293) (lf 3424553) (lf 9371900864724097204300)) (node (node (lf 4228243471) (lf 1098993765584617510) (lf 4228243471) (lf 4228243471)) (lf 14967070927) (lf 5829873772398985314328) (lf 141297579147284)) (node (lf 8389107771) (lf 1135039063399170220) (lf 7822347315643144585246) (lf 1157562556744679498)) (node (lf 129207314800843) (lf 2056315) (lf 9298077843139431333934) (lf 2550300686))))) (node (node (node (node (node (lf 565261) (lf 4697800718) (lf 565261) (lf 565261)) (lf 128657491869899) (lf 68177976049722) (lf 9150512897748741242926)) (node (node (lf 86441664369572614550765582) (lf 7231862351899992031258) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 134704470319301) (lf 3359031) (lf 9372026965513663807564)) (node (lf 3288719377) (lf 17114587343) (lf 9371648634557661675544) (lf 141303753916436)) (node (lf 12685107357) (lf 8456634414) (lf 7379481348182792060968) (lf 1157562557281550418))) (node (node (node (lf 95118293082253) (lf 2550317076) (lf 95118293082253) (lf 95118293082253)) (lf 936861435992506508) (lf 114852675792886373586534460) (lf 9371864822732938641460)) (node (node (lf 28590255439909) (lf 909817289648783396) (lf 28590255439909) (lf 28590255439909)) (lf 135254830153943) (lf 3408225) (lf 9372026971011221946454)) (node (lf 33538661834773) (lf 16242262246) (lf 7600878297068635340824) (lf 141298250596388)) (node (lf 466993) (lf 16846348531) (lf 7822347321140702724136) (lf 909804095508955148))) (node (node (node (lf 46731190542357) (lf 107756703236116) (lf 46731190542357) (lf 46731190542357)) (lf 5436465169) (lf 1056893) (lf 9298276005921082507318)) (node (node (lf 1044936280432255140) (lf 4698030118) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 104576584825608357357895706) (lf 3416479) (lf 88520081440780)) (node (lf 93696104730989123407757334) (lf 136905372803241) (lf 6420178592157042720796) (lf 141300398063666)) (node (lf 46184589230149) (lf 1135043461982617780) (lf 9297942734051098345516) (lf 738667307253137420))) (node (node (node (lf 120409073901723) (lf 882795691481792534) (lf 120409073901723) (lf 120409073901723)) (lf 6040485971) (lf 3375385) (lf 8855355999663247949896)) (node (node (lf 1062952877965025444) (lf 134148203790374) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 6241820701) (lf 6420223621556246741008) (lf 17247387662)) (node (lf 1531963) (lf 68177238007884) (lf 9150666010240467468316) (lf 141301337702470)) (node (lf 128107668906181) (lf 9372063017957162926262) (lf 7527109347266800336942) (lf 882782497342373900)))) (node (node (node (node (lf 1384593) (lf 90163309215758) (lf 1384593) (lf 1384593)) (lf 44535388872717) (lf 9372081034555501134042) (lf 9371900848231422787630)) (node (node (lf 270367) (lf 84667093270554) (lf 270367) (lf 270367)) (lf 134154714497220) (lf 3440961) (lf 8855401038958056620110)) (node (lf 7583703057) (lf 1827033) (lf 7822131139562495524888) (lf 141304022384662)) (node (lf 12684992669) (lf 7584194665) (lf 8855220874082240544808) (lf 1157562558757945448))) (node (node (node (lf 112161729937549) (lf 84664945688596) (lf 112161729937549) (lf 112161729937549)) (lf 5302214727) (lf 1153060609204256956) (lf 9371783759039157452854)) (node (node (lf 12081004709) (lf 1107975676205875236) (lf 12081004709) (lf 12081004709)) (lf 5973385241) (lf 3514795) (lf 9298276025712291807322)) (node (lf 93091568025198314593222676) (lf 66528037642313) (lf 9371765728147973521432) (lf 1125990077601628196)) (node (lf 2105535) (lf 68727597867093) (lf 9371873823335123632168) (lf 1107962482066046988))) (node (node (node (lf 47832447000599) (lf 127550328455188) (lf 47832447000599) (lf 47832447000599)) (lf 7583965201) (lf 2105593) (lf 8855364999165921312826)) (node (node (lf 475180) (lf 135247849472038) (lf 475180) (lf 475180)) (lf 138003676356811) (lf 3383707) (lf 88520081588236)) (node (lf 135252682408119) (lf 1080992019110232232) (lf 6420223628153316507676) (lf 141302814277682)) (node (lf 14228750533) (lf 66528440148023) (lf 9371864818334892130348) (lf 7748371178268217606156))) (node (node (node (lf 15944730714125) (lf 1062939679260966934) (lf 15944730714125) (lf 15944730714125)) (lf 133605361377491) (lf 3375389) (lf 9150512912042392404040)) (node (node (lf 401455) (lf 1044946171204288550) (lf 401455) (lf 401455)) (lf 8523604059) (lf 9371765723749927010320) (lf 141300800765966)) (node (lf 94905178124558541550665754) (lf 130307900154029) (lf 7895963155152276619294) (lf 141303753916486)) (node (lf 1663051) (lf 113643749955258445950812216) (lf 9150422825756193669166) (lf 7748515293456293724172)))) (node (node (node (node (lf 13490266257) (lf 3355754510) (lf 13490266257) (lf 13490266257)) (lf 130306155323595) (lf 9298289549712696230074) (lf 9371927869829187059758)) (node (node (lf 1319071) (lf 90164651409444) (lf 1319071) (lf 1319071)) (lf 52232641470535) (lf 3424585) (lf 9298239990318203011150)) (node (lf 16174686377) (lf 1777873) (lf 6715371531134182948888) (lf 1157536165243994138)) (node (lf 8523341883) (lf 111225898279994892218925104) (lf 9371765736944066543656) (lf 1157560360539963508))) (node (node (node (lf 43433863553039) (lf 882795691481792532) (lf 43433863553039) (lf 43433863553039)) (lf 5302181903) (lf 115457138711704186634616894) (lf 9150512902146787754038)) (node (node (lf 3624206375) (lf 9224254832549881741348) (lf 3624206375) (lf 3624206375)) (lf 14564384969) (lf 3506545) (lf 9372081028500401651824)) (node (lf 1098981675520925860) (lf 65978214719560) (lf 9371873814539030609944) (lf 17247551526)) (node (lf 1450145) (lf 68177774944308) (lf 8855419032465845207080) (lf 882782497342128140))) (node (node (node (lf 10330573028833030774806) (lf 137447141064724) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 14027432137) (lf 3482023) (lf 8855401027962940342330)) (node (node (lf 3020201997) (lf 1044942872669356070) (lf 3020201997) (lf 3020201997)) (lf 138003407855771) (lf 5829855753602429288464) (lf 1157552656979132428)) (node (lf 8120639541) (lf 15906726091) (lf 7896026204447548293148) (lf 141304022384690)) (node (lf 5771952199) (lf 136905775440087) (lf 9372026947921477763116) (lf 9076536751577721241612))) (node (node (node (lf 103364831715482) (lf 107756703236118) (lf 103364831715482) (lf 103364831715482)) (lf 1744981) (lf 3359007) (lf 9372026963314640552008)) (node (node (lf 516143) (lf 1126010965704917030) (lf 516143) (lf 516143)) (lf 8523604047) (lf 9371873810140984098832) (lf 141303753916430)) (node (lf 137451705696443) (lf 1135039063399415980) (lf 9371729702649489375262) (lf 1157554860163170378)) (node (lf 120410416455883) (lf 136905775554777) (lf 8855337970971087274030) (lf 9076743917160580661260)))) (node (node (node (node (lf 1946296333) (lf 115454224154638) (lf 1946296333) (lf 1946296333)) (lf 130306155323589) (lf 68727732019293) (lf 9372062977818008420398)) (node (node (lf 1351717) (lf 1107975676205776932) (lf 1351717) (lf 1351717)) (lf 135804653068499) (lf 3391829) (lf 9372026969911710318676)) (node (lf 3892740147) (lf 1153043564894748832) (lf 7600842268271616311320) (lf 1157559254988521498)) (node (lf 12819325103) (lf 1153054011328954544) (lf 7600959370658021179432) (lf 76967290454028))) (node (node (node (lf 10035389090458612408332) (lf 1098968476816801812) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 14899871951) (lf 9445881521099733975230) (lf 8855419040162426601526)) (node (node (lf 10920940896786848227364) (lf 9224416962136467374116) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 16711884953) (lf 3473785) (lf 141303753916449)) (node (lf 30239992635415) (lf 136904835915977) (lf 9371909843336049639448) (lf 141303082745894)) (node (lf 1613893) (lf 1135043461982863572) (lf 9372026945722454507560) (lf 738667307118805004))) (node (node (node (lf 32437673631771) (lf 1044942872669356052) (lf 32437673631771) (lf 32437673631771)) (lf 16174948497) (lf 3408145) (lf 9298239979323086733370)) (node (node (lf 130304007577765) (lf 1126007667169984550) (lf 130304007577765) (lf 130304007577765)) (lf 1126021967331868826) (lf 6420169578360718196752) (lf 17247158286)) (node (lf 12416639157) (lf 68727060930637) (lf 9298086840443081441308) (lf 1157559257807093828)) (node (lf 57729796874311) (lf 9372063017957968363734) (lf 7896026214343152943150) (lf 909804095509151756))) (node (node (node (lf 52228882915351) (lf 129749620146198) (lf 52228882915351) (lf 52228882915351)) (lf 64327135043605) (lf 3457321) (lf 8855401037858544992332)) (node (node (lf 12752126127) (lf 1062977062656868390) (lf 12752126127) (lf 12752126127)) (lf 17114587355) (lf 6420169582758764707864) (lf 10804838420)) (node (lf 8389107765) (lf 8523751503) (lf 7896161313535881281566) (lf 1157552661676752978)) (node (lf 1053962173398221003) (lf 69827377979483) (lf 9371864819434403758126) (lf 107756703088654))))) (node (node (node (node (node (lf 303125) (lf 111055640641550) (lf 303125) (lf 303125)) (lf 1679437) (lf 69277487677498) (lf 9298086850338686091310)) (node (node (lf 999903581619609754) (lf 9224110711864247484442) (lf 999903581619609754) (lf 999903581619609754)) (lf 134704738771141) (lf 3424567) (lf 9372062994310682837068)) (node (lf 7583703085) (lf 14966972575) (lf 6198817661073102192664) (lf 141304022384660)) (node (lf 16980091067) (lf 7516831790) (lf 7527055300772736909352) (lf 1157554862176436328))) (node (node (node (lf 112711552868493) (lf 4697800724) (lf 112711552868493) (lf 112711552868493)) (lf 1062963875027697804) (lf 139105067245805) (lf 8855364995867386429492)) (node (node (lf 99517413531813) (lf 945846087204618276) (lf 99517413531813) (lf 99517413531813)) (lf 5973401685) (lf 3440993) (lf 9150666044325327929434)) (node (lf 29140480991253) (lf 16577798375) (lf 7822239225953552613400) (lf 1157536165915082788)) (node (lf 96718788214909369626001440) (lf 16577880275) (lf 7896134297435675148328) (lf 945832893064790028))) (node (node (node (lf 5704687637) (lf 4697931796) (lf 5704687637) (lf 5704687637)) (lf 5436448841) (lf 1056889) (lf 9372062982216054931510)) (node (node (lf 3959808045) (lf 111055640870950) (lf 3959808045) (lf 3959808045)) (lf 122610245066955) (lf 3441021) (lf 88520081457164)) (node (lf 12752191671) (lf 132506789159081) (lf 6715326497336932417564) (lf 17247551538)) (node (lf 117111747322053) (lf 2023543) (lf 9371729710346070769708) (lf 738667308058443788))) (node (node (node (lf 119857371906203) (lf 90164651393046) (lf 119857371906203) (lf 119857371906203)) (lf 6040502355) (lf 3408153) (lf 9298077857433082495048)) (node (node (lf 1062952877965025420) (lf 135247849635878) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8389369933) (lf 7600842263873569800208) (lf 107762944606222)) (node (lf 3959840795) (lf 68177238007852) (lf 9372026939125384740892) (lf 141302814277702)) (node (lf 14564270277) (lf 2039929) (lf 7600896323561772761134) (lf 945832893065084940)))) (node (node (node (node (lf 1646737) (lf 882795691481792526) (lf 1646737) (lf 1646737)) (lf 59928551661581) (lf 9372081034555501134010) (lf 9150548926545760272430)) (node (node (lf 270365) (lf 7748515301152875118618) (lf 270365) (lf 270365)) (lf 134154915848388) (lf 3473729) (lf 9150548944137946316878)) (node (lf 11879686313) (lf 1827025) (lf 7895918115857467949080) (lf 141297579343898)) (node (lf 16980091053) (lf 7584161873) (lf 9150368779262130241576) (lf 1157559260491448428))) (node (node (node (lf 918828892453732493) (lf 882790193923571732) (lf 918828892453732493) (lf 918828892453732493)) (lf 43435743043599) (lf 2089087) (lf 9371846809433940754486)) (node (node (lf 30239724216359) (lf 882795691616272420) (lf 30239724216359) (lf 30239724216359)) (lf 8120901705) (lf 3539297) (lf 9372063002007264231514)) (node (lf 103366442524836) (lf 66528037642281) (lf 9371864807339775852568) (lf 1157562554194542628)) (node (lf 1548465) (lf 68727597867061) (lf 9371900844932887904296) (lf 693631310173995020))) (node (node (node (lf 47832447049751) (lf 129749620146196) (lf 47832447049751) (lf 47832447049751)) (lf 14027448525) (lf 2105585) (lf 9371873833230728282170)) (node (node (lf 475182) (lf 107756837699622) (lf 475182) (lf 475182)) (lf 122610245001371) (lf 3408255) (lf 88520081686540)) (node (lf 3825655861) (lf 1117020816129196200) (lf 7600842270470639566876) (lf 141303082745906)) (node (lf 47284235075655) (lf 69826975031351) (lf 8855364991469339918380) (lf 8560027917512914272268))) (node (node (node (lf 85837127663781805736280084) (lf 1098968476816801814) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 133055269994707) (lf 3391773) (lf 9371873840927309676616)) (node (node (lf 3288719399) (lf 1062960569982205990) (lf 3288719399) (lf 3288719399)) (lf 6376087583) (lf 9371783738148436525072) (lf 141301337702414)) (node (lf 138001394393243) (lf 132507057627309) (lf 7600842271570151194654) (lf 141304022384710)) (node (lf 5235114059) (lf 113643749955258445145505848) (lf 9297996778346138517550) (lf 9076680866765797359628)))) (node (node (node (node (lf 13490266265) (lf 107756703236110) (lf 13490266265) (lf 13490266265)) (lf 130305886871749) (lf 9372076526007534436538) (lf 9150666020136072118318)) (node (node (lf 1319069) (lf 909817289648685092) (lf 1319069) (lf 1319069)) (lf 65426781003847) (lf 3457353) (lf 9372026966613175435342)) (node (lf 32439284441139) (lf 2105561) (lf 7895963151853741735960) (lf 1157540563290570778)) (node (lf 8523341871) (lf 132507057856721) (lf 8043618178033072422952) (lf 1157562559563251828))) (node (node (node (lf 43433863667727) (lf 90164651393044) (lf 43433863667727) (lf 43433863667727)) (lf 122059751022794) (lf 140204578889951) (lf 9371873831031705026614)) (node (node (lf 3624255527) (lf 909817289648947236) (lf 3624255527) (lf 3624255527)) (lf 14564368585) (lf 3408249) (lf 9372081032898448162936)) (node (lf 1499191) (lf 65978214719528) (lf 7896161310237346398232) (lf 141300800765990)) (node (lf 2105521) (lf 65978550091828) (lf 9150566937645734903848) (lf 76970511728652))) (node (node (node (lf 10330573028833030774804) (lf 107756703334420) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 16174948557) (lf 3514795) (lf 8855419042361449857082)) (node (node (lf 7315234853) (lf 1062957271447273510) (lf 7315234853) (lf 7315234853)) (lf 138003407790235) (lf 6420151563962208682000) (lf 1157554856002420748)) (node (lf 3825541145) (lf 16846250187) (lf 9371765730346996776988) (lf 141300398080068)) (node (lf 5772001351) (lf 135805995245751) (lf 9372080991117006307372) (lf 76969169698828))) (node (node (node (lf 846764701413228684) (lf 4697931798) (lf 846764701413228684) (lf 846764701413228684)) (lf 64327135158341) (lf 3440927) (lf 8855365009061525962828)) (node (node (lf 385039) (lf 1044950569250865190) (lf 385039) (lf 385039)) (lf 8523603999) (lf 9371900831738748370960) (lf 141304022384654)) (node (lf 1126004373065261210) (lf 1080994218401956012) (lf 7822239229252087496734) (lf 1157559258209747018)) (node (lf 129206509478091) (lf 136905641238745) (lf 9150485876150976970798) (lf 9076861010750892507148)))) (node (node (node (node (lf 24740957921293) (lf 134148203528206) (lf 24740957921293) (lf 24740957921293)) (lf 114912724033677) (lf 68727732019261) (lf 9372080992216517935150)) (node (node (lf 3020234789) (lf 1125990074983694372) (lf 3020234789) (lf 3020234789)) (lf 1108007568621101266) (lf 3424597) (lf 8855419057754612645974)) (node (lf 3892756531) (lf 1925351) (lf 7822203197156533583896) (lf 1157562553523453978)) (node (lf 12819325087) (lf 16577896691) (lf 8043681228427855724584) (lf 738667307118739468))) (node (node (node (lf 936845490254913676) (lf 1107975676205760532) (lf 936845490254913676) (lf 936845490254913676)) (lf 1712209) (lf 1153061708849987774) (lf 9371927874227233570870)) (node (node (lf 11879653541) (lf 9076861023945032040484) (lf 11879653541) (lf 11879653541)) (lf 1794139) (lf 3506553) (lf 76968028651532)) (node (lf 65424633258023) (lf 136904835915945) (lf 9150666008041444212760) (lf 141303619682342)) (node (lf 46734412161093) (lf 1135043461982863540) (lf 9372080988917983051816) (lf 76968364261388))) (node (node (node (lf 50029859676187) (lf 1107993268392067092) (lf 50029859676187) (lf 50029859676187)) (lf 1728595) (lf 3440913) (lf 9372026955618059157562)) (node (node (lf 130304812884133) (lf 111055641034790) (lf 130304812884133) (lf 130304812884133)) (lf 1126021967331803290) (lf 7600761199080276983824) (lf 141297579147278)) (node (lf 12416622745) (lf 68727060930605) (lf 9371873816738053865500) (lf 1157560357318737988)) (node (lf 12101532535098593321028) (lf 9372063017957968363702) (lf 9150404811357684154414) (lf 945832893064986636))) (node (node (node (lf 52228882915343) (lf 134148203528214) (lf 52228882915343) (lf 52228882915343)) (lf 102762974726248130400632852) (lf 3522857) (lf 8855419052257054507084)) (node (node (lf 12752126127) (lf 1126034055449444390) (lf 12752126127) (lf 12752126127)) (lf 14967038159) (lf 6715317487938654404632) (lf 10805100564)) (node (lf 8389107757) (lf 8523751471) (lf 9150666011339979096094) (lf 1157554860700041298)) (node (lf 119860593524939) (lf 69827377979451) (lf 7822347324439237607470) (lf 111055640625166))))))
set_option maxRecDepth 524288 in
private def p15421 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9340868093089a191c22081b900fd1ca622584490c920604174844f0c8609340868093089a191c22081b9075a0aac03fc3f1096e12e4228845308de117c253807100720c2c02d807f011215e203ac449089e190c226864700ea0cbc00885948103112c224864908820c440dc81ad05d206041858071034e020402d80870af101d60778449089a191c22786430896192418c8317037206cc4b0835f06ba1724318896f12ba241c114801b004e00a42768557012604341748181034a1174228846f00e201cc394807492df112422689710c8d2576224844d0c8e18ec155844b0c920eb422083f1097a115423e84b908a6117c227864312c20d74318835f0b9203bc18c81b7036225740d2822901d207a404e8789017a0f140538594834b006c01384ed012606924b0c449089a191c227864308961924220895d12c212cc22984b912e225bc31d83ad05560fc24b7c449089a191c07789710f0e07a4227864312ba2584259845308f61d6c4b782b10a5a005c2ca800b017925c60ac815b0b2a005c296496f81de1e1c0f48449089e190c4ae89610966114c25c844d0c8e110418b83f107560a3a4b0c449089e190c220831906220e54121823d0c6d2576085810d0b2a0054276490781de11242278643089619240e3863106ba07a43c3407580b603bc224844d0c8e113c321844b0c92110418c8317037206c414780750756155c1f885e100da12e41af835d08a61724318845f0452009c276810d034b093401e40ef92c211242268647089e112c18b837301de069415582af0c7618bc0e38288896305f421241a581de113c225896106e60dd422481b90362241c0d28557005201e20d2c97306b611242268647089e190c225864908820ba40c084250bc2130c0d2815902b611442ca852d09620e5400b82490c5d241e224844d0c8e112c324831707560eb448345e183020ba41f88425096e0c2626284c281df113c225896106e60dd44b9835b0892113432386430c9211040dc81b101de16540ac810b0bc225bc1f884b70972114422984c309660e54184824d084a13b40c0802712b925be224844d0c8e0c5c0dc81b30e530ac4316c0590a5917862258449089a191c32481b303620eac1d781330c4103be227844b12c20dd422681b3036203bc1d1896b077d04c639480070e0103be2248131089e112c4b08375036606c4077834192e21882077c449089a191c31782af089e190c124844b12e60d6c3248441036e06b41d7815507e212e439f845309660e5407780ff0bc104c6227844b12c20dd4224844d0c8e19240d981b1035a25bc4ba8341064a0ea40988621075e2594316497588922584227844b06ea25bc4b9844d0c8e19240d98789075e04c4310496f87460c941a0896e92e711242268647089e190c1978595065a00443174971814e04d24b7c44d089606dc0d983bf12db029c062496b814e04ba31fc7730f1a112418882d90efa0b0431f4969875604ca4b0c35512c1259e3a681690f1918b60ba862c92cb1e5c0b4875092c71b5c06a872a92c31124227864306320c440db81ad020208ec2f083810c6d257e18b81b9036601624aec0790aad25661d4895892b703cc39e49598896112420682d50c89255e09e80b692ab0344065495388920c1418e4951862208f2044c1ad062202224a7c09700e9128e18584350996128a284c035006614224a6c3a10649252e15b828a927f094417d893f063a07d415b81cc92930e940a549478a1600c428e448b8916069a4a2c38d070d250e0278524928303c4059493f84a208e21f2c35906490f861f0832107c924f609e8852927705a408f44af88b212ba03bc097005201da49cc4c5093912ae22b84ab0615132e26684ca926f1314241472f86a60de2365c35306ed1b2636586c90375043e0878189014e038a396c72d0e5e06ea49ac3a5064904c60538189026124ce11781d292631314237492f898a12c2496c0f1019517ee227844b08921a6c1bf86948b8b112c2e285fa9257113c22584490c3e186c1ae85fc925306dc0d680fe92370e9c48d492781e2033a48fc22f03e52446227844d06921d260ec81d28c8b112c22481b1035a1d2432281730825241e145863a8c8b191448f82bf0e9206dc0d6874b01fe241c2268449036606b41d28753029203cc493891104cd2496227844b1249248e10c81cc922f06cc0d881328e3b0c84226844b04ce09941488275077a047c2268449026e04fc1f087948e2f0ebc08e43b387660992322c91f12460e841d286450e2e1c143c14641889e113422486470c820df431a46458c8a1c743ca870582ce245a322c705035a06cc0a482bf089a112c08d864504c9249e226844901e617842ef83c904cd249610b83728e0b04fc3ca82bf04ca09ec38249238e92241e2258449120d248607c80b6923f1d2422584490752241e483840e923b08b43b6491b889a246622481b3035a051c1ef464587620ecc3224917827e047a48ac1290239244e10381f092230f34487c3cf0c39242e1e68698921308b40f945c5889e112c48485c48e93112c224832306a60d5c48384110e920afc48581f3121b08c4379490b8e920afc0d681b701fe07c407980cb1213113c225836106c618623a4c71501e6033c0b387488b8b17141ae85c2920f06c40d68172920b08b40eb490381e6033a480c0f30e71) (q (ReplayFast.packedGroup 6 0xc440d981ad054a0534352804d00e90fc60bb865e872b1334242434187560ebc099862a849312b423541cf839e077c0ed806083bf03cc39a41cf81e61cca0d2c767045a1dca039c18100e5042e1d784b081f7113c22480fb065a042a07dc44f089203ec33a417d88d212ec253413588aa1182098c4cd08e904ae2268449073e0f74148826280d71da43bf82970f210096227844b0892009403586b481df1d3c3c881b3035a03ba085c3330b79041e3af82090ef103ee19785a080d70d842eb4025889e11241ae83630ba9007e00f80250892113c342844b0d1203ec1af806b0b9903ee012801f0e56001c38140db83d2072205ec01f004a113c224868508961a240d881b701d217341af8962803f112400f85a3089a1a1c2278685036e06cc0d680bd06a20d2c0ec832701fe05242fe8075015e1d0439a8381079a073a05ec44d08921a1c2278685003e168c1978061089206dc0d680ff0bf90186079873a803f007c00d809d08921134343844b0d12113c3428441002219a41578249065a01842e680a70c4a07241d7817d02aa0fc425b8451090604ac05e878902620d2205ec44d08960c5c1df83c507460a22030c10706be05fc06d8395125e1202017c14700e9007e04e844d08921a1c2258689089e1a140dc81b100c20cb419786690b460054278802f0126007c053862502fa01e42ad8155002e14bc158804300ae04b449b8466803f11242268687089e1a14030832d0cd20cbc2d1801509e200942258689037206c42e6835f0dae007c05e402f88921134343844f0d0a01841968669065e168c00a84f1004a112c34481b903620ebc31280a70b9a00bc05e4061826a018205ec0790ab5018607d806108921134343844b0d12113c18b8351017a0eb433d81e9051d02f6030844f089a112434385a302b20d4404e80bc81f70184224809d089a1a1c22783ab026a168c1a88159017b11242258689036206e403c855b03020ba404781a509e2113c2248685049a042c2258689088206dc0d680bd08f211ec22884530986117c24684250076069c07d81031255069622784490d0a042c22686870882004c05e852f08fa0ac422a84bd07e104d6061806081df03bc39e4131836606b4193873f0f2a03be0a4813f00e9018636a80010e01009622684490d0e113c342844b036206b41bd802500c20dcc18f8353021e0d2c2d18175065e259c32540618896112422686870d12189409883af089206dc0d680ff0e7e03cc2fe40258896113c1bd8449089a1a1c34280e100c2009407781310f120cb419786690022168a098c44f089a112c1df832306e503be225844f06f603840d981b1025d018622684490d0e112c34481b303620eac1d781350c490096225844f06f6006c1ad84490d0a110418c8311036e06b4195837306a60d54030855b004a13c4049810d049a0e5425a845708c600e4080823b0bfa00d433c40618892112c3448441062206c40d6808f05d2060421284c908ae11cc038805b02ee0b7c32580610d0102060d981b100ff0eac09a406b836e06c4072402f80d603441af801f005e1b5a03ac44f089a112c2248441062e1924321864700ea18bc12482af065a0d04098807f0b92041c1af83950966114c24a81a503bd01fe2248131089e190c226864700ea18bc19680ef089619240d981b100fe0ebc31080810c620d743c3813508b3113c22680a706a106960de828e81031124226864712be14b40ad809100ea18bc157844f0c86092422c801b0052009c2ab84ed021a069422e845f08c21144229845508de11a424784a90102015222cc449089a191c225864900fe0ebc310895f0a5a056c227864300ea18bc19682af049203bc18c81b7036208a407481bd013a029c0ef85950932042c05e845908fd01fe224844d0c8e257c296815b0262113c32180750c5e0cb4157824901de112c324844106321e3c1f8835d097a18c422a849703be01fc0de82288bc3030c05441318892113c321844d0c8e01d4317832d055e0924225864908820c5c0dc81b3075604c42e4810706be0e54259845309720fc40ad862c826304c4226844b089e01d41a48321077e0d4407781b70362029c072407f803611242278643089a191c03a862f065a0abc124844102b60fc425c845300fe024422f8557004a13b4086803c80ff006c224844f0c86113432380750c5e0cb4157844b0c9211042f0807f06ba13b4013863082630eac224844f0c86113432380750c5e0cb415780ef0896192418c878706be0d742e486310c7608a400d8027005213b42ab807f02b205542ca8621014e04c231dc449089e190c225864901de113432380750c5e0cb43c3835d0c620d7c2e483ab06820abc0d981b1050a18ec00d8219004e00a431f84ed0aae0e8403f83bf02b225ac2ca463b8892113c321844d0c8e01d4317832d08961924077878706be17240db81b101cd0d0603a81cb08961124324844d0c8e18ec1d6844f0c8601d4317832d01de0c640d981b1120e18c4114801b12c225743c7835f0b92009c01484ed0aae1ca40ac8155068216524b0c31901de11242258649089e190c03a862f120e18c4114801b089a191c19681b303621e1c1af85c9004e00a427685570e5205640aa859512d618824aec44f089a112c1de83210691241e1ae81bf0eb501fe22584490c920604174844f0c86) (ReplayFast.packedGroup 6 0xf242ee43d7889211340868075079a18421ddc0f30e810d460db81ad0dee010437a810108620bbc1a0c0f30dc50bbe224860905d308b437542dd8f2a1e0c125875e82fb0c7c227844b02f90b6e39e8791027e1d3a162c403080201ba155c95506e90a96079874284ff0824388424581ee2552120c44900de185420085f084770df427580330ae508a62e1837d0b81083615f823103e505f61b9820703dd05661c183810025052e2f9866f06fe19aa0a3c111007d04b617e843e821b177c487860e821704fc05b40fb84aa0c72074c3bb085101e604b807881170ad417f82510639021e185817d00a501fe1d2840e80fb03cc39b406f86320c440db81ad00dd01ce169829e80df08f4081844b08921a6c00983810c3d017e256846280730434126803880bb0e7c1ee4043864e0c92020c319062208ea017c39f025609d41de4025804a05ac0b38754804b1c7c0b4870e8047004c22684490cc60cbc2cd4013889e11240dc81b1005e004c03c85668027112422780230d3a257c2a0844b0d6a0ba40c08013089a1acc158815b0082010a009c013089e112418b8311037206cc0d6805b010e160402e805f0cbe1aac16f840b00fd008e009844b0892113c35a818105d211343598441062e0c440dc81b3035a0eb4155802300b6021c2c0805f0d560b7c16d83fb04be108c2638453093e09fc022807280471124226844f0d66112c35a818105d20c5c0dc81b300e60aac047815b008a0092009c013089e112403786ab05a6008c2278449062e0c440dc81b3035a022c15085810d4a012c039406f8892113c18881b9035a01bc177808b0b0101be2258449089e1ad4037865f080201f2037c06f017b06c40d68174810306cc0d6814680fb004c02d81ed0896112422786b503020ba422686b3088206cc0d882c50942116c2608341084501be15f8023089611242278317062206e40d981ad06ae10341d283a902960a8c03a86a5009a01ca009c023089e112c2248311037206cc0d680870b02004c355805f12be1504024807500de1c7c1ab8949081901be2258449089e1ad40d881ad07f610041f84043811e0096037846f08a2119c02b40138892113c18b81b9036601cc0098449089e06b418880230372021c2c0844b062e012c02486a500ea009403e869d04d20b74151835707ae103a012c449089e004c02180250d3a01f602286fa8027112422781ad0622008c0dc80870b0206c403e805d0cbe020434e895f0a82011400983fb02ed0206224844f035a0c440dc80870b02017432f8043062e06cc03fc02500e701642a040258892113c0d68311004606e40438581062e012c02486a500ea09a415183db0049004e2258449089e1ad40c082e9011e00bc22686b308820eb415584230986131c264845108a6115c23384a5093e11cc185828100e6083405e81f50d2e091412084f90cea005400985bd0a82056402b4043836206b41ab8176804b0f5c19240238896112422786b503020ba422686b3088206cc0d882a508a2130c011802506b6042c212807f0c550096011802f089e11240db81b3036206b407485d5004a010c06b86c880870094224844f005e06c40db802301d21152012c449089e008c15284510986112c35a818105d21134359844102161094040862a80470a9422884c30896112422786b503020ba422686b3088206cc0d8802306b6042c21289690c55008e02182a508a212742258449089e1ad4174802f089a1acc18c81b70362008c11481bd038e1a741d682ab050201142a0801701ce02a2011c01f005e06dc0d88023004a1b5a011c02f089e11240db81b100460d42012c0e70049010e15284510986112c224844f0d6a0604174802f089a1acc22083190cea010c34e83ad084a0d6c0e58229003e06fc012875d078a029c07d40438892113c09680fb08b218ac021895f0a810d4607385d481f7113c224844d0d6603ec1a8870a88b30a9422884c30896112422786b503020ba401784410632029c2ea89170756108c212835b004a02f4114828507f60a94228846f0896112422786b503020ba40478311036206b40ba865f08021aac16e805b01b201c2096c09d054a1144241844b0892113c35a8181089a1acc096862b08b20eac48b44598892113c22586b5054a114422686b30302120c04e812d0c56117c22c80a701f61c0222fc44b0892113c35a8181054a114426182e908821094047846f00e6115606c85d4825b0ebc0aa812c854b1124227808f089a1acc233895f0a820ac40ad805484971134225828504670e8c1de4109897611a2082c48d034d00be0178449089a113c35981b7035a003c00680fb06a21bc439d80fd01e2186a017c449089e06dc0d684f9005e004433a824b02120cac08281030c350416224844f062206b40dc808b0b021134359895f0a82056c1588091003611040828031007a1b7422f82a508a60f1c25c83ee8213113c22481b7035a13e401780110cea092c07e861b063225440e78449089e13e422686b312be150415880910036112c35a84410d2e24a430d8035020a1bac01c8233045a11843768455043212a400f82e7061500be224844f09f216f4084895f0a821134359815b0562024400d8311037206cc0d6808b0b0211ac01e845f08a611a402a8049005d11ae224844f06320c44122823d0d2d0a962278449062e))) (q (ReplayFast.packedGroup 6 0xa444824187882e10340c3842c898f22cc004883a898b08bc24044c38016001c42d44818902074a260c29103a912f6164831c8977001c42544b9850a073225bc3a904e512d611681ee896704841e2442f81720e3419c414383d2072a028c14300a107160ec81c48827001c4224385871a0e140f880cf06ca10bc15f8165083210462098323082112c607980ca895f03dc06544ad845a0742254c0091061123e2478492894f11d444a44a584ea072a250c885001220aa249c4930395127e13a81cc8937034424d849d817202a224dc20706c207240ec833889330fa41db4497845e07ba24ac48f0391124e13a8262892304a408d448f83b20752246c8a109130024419448784f6098a1c9c1670909034e1c980d306d1121608e80cd0242034405644838012233a240c1ef03b2081c0e44047808e046a23ac007108d075e11781d6888f14244a342a188ea0a82038c08f00e110d6221843487db111c1f6403d812600f202bc09100ad014e048805280ab024402a4421888a108223fc4bb090d11f6262849a88f71314244430b894a0c2a0d3c491034d020e04680828077024c01d4085811a021209cc357027104b6224812c81d3112c07441478136051a01cc093007111e60ac85fa807f026c01f4475801e246a1cec44f07390e6e227839a8733113c1cc40598132016221fc355124910b6225842c887b112421f43f9889a0fe2215c449087910a6225842a831b112c2144077831a01da235c1a7061612bc24940a1816a028408d407580ea05640864463846a075a120c29903ad01d603a844d08920902201c44d0892004c34c832d0cdd0f3e231822d0dd901fe225844900fd0cc6009844f08960cc21a8c41b0f110cc632683ff0d290a563b687670ede06e411dc431002504e6225844905ae0e9420640898e4a002c3ab40419222003e00780b900820c6418881b7036206b407e813902ea020411e80f7011202cc2354089889611242f386090c0e176c1ff83510e8501d622684490112242c03a408987920f3c31a400f801e022409cc13906420c7c2258449036206b4207840d05aa05ca044c04101ee0c4418c823d036e06b407e8139063e112c22481b3036205d411d847308c6182430385e701120ffc19387990292100a11dc1b1035a05d402080f706220c6411e81b701fa0a52044c0890e75003e0db81ad008203f407b81f5065604e418f8319062208f4194846308e6003a0dcc38d0ed104ee227813b03720ccc197866a8373113c2268693066219b2044c04108c604e418f89590f1a108c3b9400f86220c64020823d03720224007823b065215bc38c807b0e1508ee0dc80410112113c224823504761c4c384807b0ae911ce16982048807176c22684490c120f2c30243ef88961124168840c8653113c22685890c0a0cbc30142db80261a6419785ac852b0094229429385ae1912120c2db0d2104e6150813883eb11340fa413b889e1134201413980821134224844106320c5c18881b7036606b414f8149065208f4081832b01ee04343b687410ea61e0c11a86010bb618243028293052a04e409d824107de0fec25c843509761342237c0b9016511863b784610f3111a6234874087af11341eb446b846a1cd2120c44b008203c430384490c121e641ff892683eb07d4120858f065a16121ebc3d70b6e0cb42cf44698e6a0a5c39c4463846208d43b14461852e1e1222fc44d0892004c357832f0b751166227844b00261aa41ff865688ab0afc1334405883610120a5c44f0892052a1f8c431080d0f5e227844d0ce21a9c19985b485431134224831706220a820fac44f089a07d21a8c755027a1c32177c29108aa0f820bec6990c0a0dfc3494073889e11241eb8600808306dc0d6804101fe0c9c2248321063e112c039840f081a06c40b982d702f90a8604082a107c105f618c8311046e113c37186f10dd605f437642db8c660f2c347404188920c8418f844b00e6103415f81b7036606b407e86e30dea19144ac82d70dde1bb402081490dca04fc13380f305de0f243204241865e0cc42fb41f58c2e163419985f480e70d441f881b1035a05d40db80ff0dee01cc1938241089e112418c8311068207d42f885eb06fa08f42f341f5863e113c22582c502d20b6c1ff86190c260df41c686070e9e07d41b942db863e113c226844b08920c6418b80130c3a0e3419684590e9d0906226844b08921d3439d806102d217c42f785ed07fa17a4169877d0e2e1c72039c35107e206c40d68175036e03fc37b81b302920d04039875302d20b6c2294073862e0c44218810d00e6090222cc5f908b20dca22dc0f3016d0fc61f881b7035a03fc0d88177089e113401283410bda17ac197832d0b0600442f14459842e07aa22bc159089e1124326837f0c9d115609b811e85b706b40d98149063e113c22584490be217bc2f585d907fa17a40fa83730bca0d7416d4453889e11242f385f106fa17aa1f8c1b1035a05dc22481b70dee040437886df064e05ac37186f501e610c42f843518dda0c641888351064e08dc1f844518bd60ffc30c442588961124304860708470ff40f944038b5216ac196859c87e306dc0d680ff089e1bc437186eb02fb03cc1168603071a05f4379438988620e22086c44d089204321edc44f089a1814301832d0be50f5e348837f0d19043608683d70796) (q (ReplayFast.packedGroup 6 0x41e0ec81df040e07d40e48013020e0bd40a6801308461d620a6c15b0656076410381c9037d041e0ad81d9040e07d40e4815504160abc123841d08820c2c0a68931020d082e35c82090d75055613f8714820f0fec0ec81df02b6004c0fa83fd083a107c0aa841b0656041c0dfc2090b41041e18882d90026003c227844d089611243ac875d04160e8c1de8071032a0f742b083c9020d0556103844f0ac60724038820f04161d620a6c15b03ea10741578441048e12ac1998363040e106c0ef801307fa0fec0ec844f062e0c440aa814d05b2072408383c905461a7a0a6c1f502b6081c0ef801307fa076422781b3035a06fc03181c9020e0f2c0a6863c837f081c0ad81f50836077c00983fd07fe0fec0ec844f089a112c22c81c9020e0f2432a826d032a0ef432881bf0eb9055625f83fb002a003c18883c707da0554152821105b10a9622781b303620f5c2e9896b0c5107d60ef83fb089e112c18881b1035a07d416c86a9058a08a60ba865c83eb112c226844f03be1ac40ec815b001e08a40fa832507460d9410381c9020e0fa43bb82090eb907d61fd801506b1056e0ef83fb002a003c227844b0eea056c0fa86a905821dfc11d82110f2107d6225844d089e077c0ad86b100260fec00a831105b207d43c883e907921e3c35183a3032a0ef20fac31105b2076400a800f089a11241d3876907ba076c0ca81cb0eb5056e00a877503be004c1fe83ff02b5077e0ef81d903ea0e34152424d83b200540ed824c854b005418c8311121a08dc211840283eb0cb40fa81de849b07243ad41f5889a112c22486b7002a0e340fa8229049310c43c8422987f600540078211874e0f920fac3fb002a113422583110efe0b6416086ac83bf00541c68774839f02ec05941a783d20d220cac31104d20b6209cc76100121c1a011c13900460b1422f4139889e11342258139058a0ff432e8661065e166209cc44b08b204e419785b907fe165a09cc44d08961ab41ff865880ff06c40d6807f027205ca0c0c1db03a505f61d483ee802b24a400a417b84ee09820adc0cf02b207ca0a5c44f08961142039c44b08b20dfc2f4837f00e504ee2d5844f089a11240be40c7800e1c1a044c37d0c3101ce1ff861280bf1d0c3cc813f0ea900f63c184310f0900ee07b8340802b1134227800f002a0d2c1a481f5018607a404483cf008100560fa844f0896005401d803d06e900ee0fa8319062208dc0d881ad06a6017c1b6803b0b3e031c0ba8456807707d400a83530ef61dcc18c8311046e113c225803b02960f6c2d5832d002616d430c403b83ea0c641888237002a00ec369805f06da0044227844901521cdc39380f301aa08a202fc1f5002a113c225837b007b03442588736807707d40e780150ec61dcc18c8311046e08840e486ed079e03dc0088328802b005400bc23105d1005618c8317062207d411b800f007a00541a9832507520e9414f807301e611a200ac03d01e60c6418881f5046e11e409d814b039e1134224801500c21d0c21182da802b03dc07680f506320c440fa823708f206f41ad8449002a005c1528423002613d402f824d0036088401d801f08ba0b9c23e821080bf113422484410362004c34c84f50a6a024c126803b02b6017c0d3818100f2157a01ec319062207d411b813b0296113c226844b0892110430486030c0e18140ef8329071e0e4400a801709ce1474049815b05620aac05e85e702f606540d3805f049200f4000805683bf0c6418881f5046e109209dc1f506320c4411b81d903be08b409d83db084b1094155878c8277018418c831103ea08dc23c81df045a07640e7813b08060dfc2db8423054916de226844f0d26003c225831706220d4c1b98375129a0c9411083a9074a043c14f86270d1a0ebc1e4879483bf076418c831103ea08dc3b385b703be0f6a2dbc44f089605642d5832d00261864155876f0b6b0ffc06742ab889e112c1a982aa8b570564227844d0892185c1be861c839f0c6418881f5046e0c5c0f5814b039e16822d4c353129916863b9876303b61d620e7c44f08961684103837b01a2073c06545a1862e0c640f5831103ea08dc0a5844f089616842d18353039e0aaa2d1c76f0ec2076c3c645a186320c440fa82370b42168c0e7842504621baa0e7c317063207ac18881f5046e073c0a545a3862e0c640f5831103ea08dc0a5822d03b6018421245a1896a1d5a114c2290b8d167e0ac844f0892173c1bf85d0887f0d5410d820083eb168c2d08317063210fc0f58355089e112c1ba80d10b3e052a09dc1f502b204ea0a5c44f0892052c0ac85f506fa17e22d1c355001e113c226844b036e06c41ba83730696086c06180e28b43113c225835506ea10fc068822b0b42077c06545a183a6167e0e780ca8b3b0d54100459b871a0da22cac6e70dd20c722c7c3a905aa09c21a6c1d90699159e07985668b1b03cc085449b801220921c2c0d1093602b41c28121018e04722c4c231099b03dc26680ca8b0b03440568121040e0d8c0e682750771160e1d483248b030b5425b449d81a212722b9c0091095159e23789550151156e13b885085730ae402c455782260e6a297c0c30155123e14b848e8a5b205c284c0090ff513e606880cc80a30a6c02844f1852e0752276c8cf09d7002442344cd83de0d841c344c9845a07cc15f842d896e) (ReplayFast.packedGroup 6 0x1762188752805f00540948702804b00bc00a8025004606dc0d881ad0e9e05d40b480ff00b900be00a8025004606c40d6874f02ea05a400a8017001e112c22481b7035a03fc4ad85f10bde0ff419281fb00e500960078325004600941628017036206b401783fd0026007c1af81f702ea115c064402f804600941628017036e06b403a80ff005e07dc2e280d1019101d6011806f004a0b14227844b036206b41bf8228805f11e40444025804600bc20d806f086206c40d68175001e1134224840502d200943a983dd07be0a4403a838d06fe1d34227800f089a0d2c05c802302d204dc058873080eb008c00b800f08b20b4c192874b03f205ec130849f0e8900be011800f089a112c224802f07ba034c1df812100ea1d4c063c169023901d60078449089a0f7400b81b7036606b4218801f029203fc03a81f7064900be226844b018e034c1de83bf04ea0484011802f023205a409c4119862e0c443a2824b053d00be011800f089e113409c81690ea600bc218874d023207141a4413980460fc408e875281a7008c3ca896507e1031e226800f1231017e0a580128047003c227844d0272008c0d3878c804704e400a8793036e06cc0d881ad00be07240ec80c70e5a008c1c68339093a0da2011c1b7036606c40d680c70e5a00543c980230f2e04e42c284af0ded017e09c80150f26005c10382190db203642cd40238eaa04e412587850276008c02f80d282771e140118460826b086406d40d3889a112c13180d3023503f613d826480fb0bdc0cc84a280e3152c02485028083151c02584fe807301c401c813508e1007e08c801e805f0e3411d4023801e1134225802e802f01f418c83110472008c00b81b7035a03f400a844f089600ec020860702761da200bc01700f9008e18c83110472008c03e81a5002a1e1c0db81ad0de2040407b844f0896181c09dc1ef06ba180a03ec07d0e6e003c227844d00461dcc098c46f069504ae0b480ce811301bc227844b0112181a08cc01306ba01ba069c12104ea0f1205ec01300de0e341a84083802a1134225843100de0f441338263075a0b1413a878f09660472035c0f7019d0196169820280bb115c229405b84320802011c319062208dc011805b002a113c0db81ad00ba06e437581010462019202ec22d0076251202dc01500ba1e3c02d874f01061c0c1488015089a112c22481290236047409b816502d2059c1f087930e3601ac16a8410810700540ea876880bb008c00a80830ed202f412580d302320054007844d08920a4402e806a82330054125877f089a112c24a81c704ce0ef416083a10f25034e04180bd0496072c13a80150efe003c095806b04c502f600a80830eb60024381408380b60cac00a844f08960c6418b8083017a092c11181eb01a60d841b1867281a7113c225866506be199a05ec44d0896016c01180bd077a09d4007844901a60f74148800f025607543b240d380b6008c04180bd089a112c06983bc820f0a5c13140d38656113c2258319062e0c4411b80d3071a041c34a866b06c607ac0e38676820f035c18b822d0e8e1c941c2828881a70054069822d0529034e1888317053e113c22581b1035a05d40f7836106c607cc351865d058a118205ec1b1035a0e7c1d083a302ea0c441958015063208dc14a838d045a12b41988460810700ec06540238ec6008c3bc80150eea016c1c68013066a0f240ea40238ec600543ba805b062206c40d68083074a0e9c3bd817505b210bc0114083801e113422484c107b9016e0db81ad00b60c64188823701fe04ea02dc2a100b5019607b860280b70cb4009805b03b20cac03285a30f32072c1f483c904ea1e5c12582630f09019604182bf065a004c22584490822059403283a1017a0fa41e5811f0ea101962258083057e11242088165065a004c22680bd07d20f2c032876b077e048408c874680cb02f40ee81db065a004c1e483eb06320c4404182af03b20cac18b80d300ca075c0e4859480cb076403240d380260bb400a8441040e12d43ba86bb06ca034c1b4843305c205fc23540bd86320c4411b832d0026020c17682af00b6113c22584410d7a1de43b6891d03ba1a5417083870956065c2698434810700540418775002a1da4489824c81070cb40ec8319062e0c440418365040e072405e82090eae247c2ca40bd865607641038064810707641958083040e07242d0820912121d5a041c1f100b61dec19681d9002a0c640418223039609d405e8777049609943b840bd84ea003c226844907560fa41d78779074a0f7414880bd04c21dc205ec44f036606c413481330c51020e0ec832b00cb07242d0405b83b20054227844d08960c6418883fb03be004c0ad81f507fe0ff420e841f083602f402d8065044619fc16c808303e208cc3bb4083889e0c6400a8223062219fc16c8013001e1134224826b032a0f7433e83c903e21de2032c1cb0106019413a81bd0496041c148826103e21dc2083c013001e113c22684490d3e0f2402e826505b9020e1fd831105b2092c032c1f10eed016e0098015089e113418c83110d4e196c34182df00c60194113822300b615942bf801b0396066417b8071032a11b44af86a1026214fc0258082817b07d40ef801307fe0fec227844d020e02f432d410783ea077c00983fd07f60c440d881ad020e016c16f817708b1)))) (q (q (ReplayFast.packedGroup 6 0x85c0e442ab88162532152c0f707110a8e06884af09621b82053c0a707850a861a1808082bb0acc00a40bf817e02a2086c15d02190a7e13e88d311b209ec422427d84fa156c425427d84fa09e447d4295874609c2149c3a107860ef415d816107f1063e0c7818c807b0acc01e407380e6072a147c25b06e501ce0e6807304e10a2e10c81c880af0b9402b407d888601f20c3c357030d0a26004884c850f00243d94281884e103213fc25b0aad0986116818084a7094c130426d884e1cba130c1d304c202ca108c357042106ee1ab81ba84d70c9c49a426982d21212133c34f022a0e6a0e1c29904c6070c0cd41a98186056a096c2991209017e19084270202103c02f81a90259098605c834c84a70e2c1c3424d81a20dda114c42704520402125c4270785092609f892080c3018405642478012212211dc39f07e60f0211cc3f307b908de00287de846700143d94229881a068421e4133830604ca113c0d70195088e16b814e84230b5c101420f82ce240a105c13d08b5082607c856e83b7076c0cd4205801220e20ffc001107507e600181f883ef07dc3e441fb800e1ee20fbc00303ed07e600387b483ef000441a41f5800a00243d841df82d224520eec885000e20ba0e8c129034907160058488837f002c25441bb85ae08120dcc00b036f001c42b41b38012208a0cdc29903a905d60ba880e82ff05fc40780070ff904360cd8012807b0814086803c83630c3414741ad862a0a3a0d3c80b045a20220d2c1670239065e07981ce832b08ac22a8204830f0b440128059040905fe005817480af0ab402b407d811a01f201dc179007505ce127817282970c9c0a54149864e052208cc355023105f606c80ca804b0d5c012402982c600a2058c1a1016105ee15f8177852209ca0bac0090ff105ce12881c882b703840544159815e01540a2839508c9015e0228057050224e42334155868a0e720a7c3550436080a0a6c169019900ae04d80970055052e1f9834882930fcc1a5413b852e121a09cc1db03a904c607b8386823f0a1c00a4119842e080a086c203049e0812080c3530742109c20a40ff84a60e7207dc47305a60c8c13940ef843207fa074c357030d016612783a9096e016413840e78e920722072c41b06d5037e1f9834e81a7038405640c981be037400940c1831603a205ec29904c500b610d80e1005902c617e8409085501ce17c80728117106c1dc408985820992041c0c10151020612d839c80ff0b040f9407585a212da039c2b5003d01be13c883280c70614031894e80c30dd40c5818c80bf0c7c1bc837500bb095c1ce4059856600f617f80148077064c0a7848a8073085c2ce402f831e0dc42144029857a0162012c2d10405008e11081c8801f003c25e401f801e03ea00dc00f0115005e007893e802b003c18e40138376003e009801b0742003c3a8801706ae01fc3ca858d0e7d003e00b801306ae01fc0d981ad0292003c01d801f07d20054227844d12520e3430b401f802a005c009835700fe2514115874105260812007c01700260d5c0be807f001e113c226801f00c20d240ec80f302b21cd423481d0803f005c009835700fe003c227844d003e1d04098878a803f005c009835702fa01fc18b831112520a7c0864015802a007c3a7801300360e843c7802f0239007e00a874f0026005c225844902ca059c20882d70e35006e00b801306ae112c22481b1035a103420782d702e5004e03a8013004603cc0b487308027008c00a803d00ba01bc009802500ea107420f835f003e06c40d68175089206dc2e5840701ce009c01482c301ee006c27780390ab10096012805f073e00540394075804a017c1cf801500ea01ce039879080eb0174037801306be032a039c1b1035a05d402e803d0046005422684490e9e05a4041811f079a198a02fc1b1035a05d402e806f0026005402f878f06be032c079873e80bf008c02e806f00be005420d81690e9d017e02e8449036e06b402f80ff0e7e03cc2f8405f889a112402e866300de00f412f8317075a0a2c329405d807a008c00a8025089a112c0d881ad00ba0e7c0ba80730e9e1e3c0b4805f002a01cc011802500ba1d3c0b4803d073e1e3c0d881ad02ea11340d983fd0e2e0ecc099862280e700f4012805d073e008c039841b0ea20ff41ff844d08920bbc133407380ea0a440398023058a099c01e407580ba1124226808107c1017e330844d0892047c09b83e1023a0a441d8826280bb008c21883bb004601d40d881ad086205d400a879100ba05a404481b701fe017a044c35f06fe032203ac02300ba05a4039c1b1035a05d403a403d804a008c00a8073007a0e8c1d380b101120922058c4310f2902260398025007a0e9c011805d02d2106c0d881ad02ea01cc03ac44f089606dc03a403d80e6008c00a8025089e112c0db81b1035a1dfc01e839f0f0205d43a5841b02d201d632e837f020217ba039c025004600540378073073e0e9c3c0841b0efd01ce03780130046005403980750efe0d7c3a581691202032203ac01501de06c40d6802502ea0e8c227800f089a0d2c03780130046005422481b706be106c4b285cb01860392039c0250046005403987870efa0e8c05e4073836206b40ba8013004a008c00a844d089201cc1d180750e9e1e3c3c8816907d2198a03ac38d002501ce00a838d0efd) (q (ReplayFast.packedGroup 6 0x25043df4045830a017c0c483a1084e0ef40b080190226004c02081a102f20cec155404186a6109c1d0823c807f0e7418a83f88067068c0ce840e806302e41d08427049e0ef200cc3a1084e0d4c1de8019064a0dcc02f8027067a00c4127402784b20444013803e80630cfc2d4401f811a024c2704019884e0d4c1b9818500be0e841de8161003e0fe40b18293062a00c410d8147021e0062018c18500be06241d08427077a05840e58257051d007e213835306e6061402f83a1077a05841fa80dd12da00c400f801504b2093a018c3a1084e0ef401481850742109c1de805f031205841a9837307ea0374009843902f2103c0b882f905d625b403b80fb033e04640818191078e0d6c1d583fb006200cc01a8037086a16cc28d85bf0b5a16f41548091009100de26784d10612042415285b1016214640298592806b16bc2c583830b4900ce1e383fb0066055c01a803700aa119426584350af205642ba403785520ab42be403582ae00d401b819909a2042402a82a9055a1a2a01bc1570d22182431b82a902b100d60ab8035008200dc0428477021211fc02a80af05520ab431c40418aa6187c306861b088a0ab41218086806b06641c184d10212015415482ad0c1500ce01984fd0a020e0c2824033808a00cc28f83830a7100ce04782e50066010401a82a70a7a0e0c29040458a6a14741bf85328083090c2a083830a4500d6125807d0a8500ce027850e806306141d08427077a017c0c4816106a60dcc1fa803501ba004c21c8179081e05c417c82eb061e046403b80fb033e040c1ad83ab07f601040478031004e043c1128209037a00cc022804d0096013e28985110a16090c097404d8a7614841c085308097013c15385250a5614a4024c243049501162938537009e1432019c15700ae012c2be80490c7100c602f818503120e8421383bd02c2004c1a9840f02e201dc0cf8103008205e407d8119075600c402280a702b6082411281bd0065011607180c5044207ac00c4031830a0e8421383bd02c20d4c207811900be0624009819f02e201dc0bc82bf0206081c136803103e21ffa01ac215002a0b3421b8178806701c40c1815700ad00c6036804d00e2060c0188045006a00ca036c041022a0ad40d3806d0f4a24243d14115822a14c44a1850a822b0454022868a806301c40c180450a92137c018854e8067151401984dc856b01c40228182806b01c40c18037006a011426d412f854e092a06ec05f01ba0e8421383bd030a06240b0812e854b0b8c210424b888a0b8c125428f862a089212ac113073907ae0f58255051d09b60c4825781c204ba125c30b06121082029c2a700a508f6207843b087208f418a839707f108f611e839c83d70aec0f541838306092c2bd80310bfd092e01980350ae1060e279824b09d101c622384d909aa00dc26b404d900e2424402404180e20104027804d09f502c62ae85690706154202fc3a106a60c941a9842706ea0e841de833b0162105420783d300bd0456022804a816306141d08427077a060c0b0812f04da0e8421383bd06a60dd412b81150151017e1a980b100bd0a8e11a82a483fb0d5c16881fc853b03dc0954273874e09ca0afc01902be0ae2073c801053a21e443b80e7040e125a073c49b10ea21dc400829d10f208bc073429d9002126c43a88770072086443e80db10f600b607b8116801b056c006802c852b126c43a41bf837e104c44940ef859e03ba04ac355042e025204bc427039209b404b83728097012c02685768503000c3d7426f85e20bcc2d64163857a058c1fc424f80520062125c38309ed014e022805284730bcc2d34199833210d20e3c22d090106ae109801480d30d5c02d828b1246094403441858742092a0bcc3a106a60a020b9c2850529019e2c78067042105b60e5814b04ae03220aec2cb035505560cd81d9094a02f20a9c22f0999045e11a8944807705e408b803b08f605b2029c153009a014a081c183020503ee17d824f002901e6193823880d30d5c06481c7059a080a033c2d30432084c141801500ce0c0c18380fa80cf01a4033818500f1053e0a7843f05f6086c1578173039a0adc00a415185a209c208ac11502a902be0a880af0289021e04882e5008a021a098c13102ba2092126c115068e020211ec3f700290826104823d0a2e013c28a423d8092012c2c842098ada141c026856a836b06d445c80d90f9506d606b80d50fe106ae1d3829d04e504660c1819d002500e601c8119002e0aba0c3c251002905760a0893c826304f409f8828823f07840e4407387460a1400ec26f003a01ca086c01d02b900f600e803c8207007408640cb803a061a064c01d023d026e00e80c880b3007402c400f803a003a00fc01d003d006e00e801a802f007400b4099803a254a00ac01d0029004e00e8012812f044c0404095846a03dc09880cb07160932038c0710aa900ae10b835506e5007601582a3003a025c00086fd0db602540248920812b1bfc189809b012a0c6c0da81ab01321b6c081823d046a111c26c40978d9a0a8c15a86cd12421b0200ec01d00021b0436686d10626025418d81b5035608f408182350411007636286ff0db608d4189831b047a026c04a80970a92007427142b5827a1b3a159c35506f10a8e15986c700570a8c01542b380021be2158c3a507c5029605d80a4855f) (ReplayFast.packedGroup 6 0x2264278819b0289005e02f80b30056017c0318017026a03cc00d810b000200c441f401b8f821c1401887d4802f082c02f80f30056019c05b8065027e005c145892303c20324077801b013200dc07540678002208a032c20b0f79018e4198001026a1f1a02fc1ed00e2017c001806508b5017e0f6807d00e100ae015805f1122226c418891502d2059c44f888306ae019c13588990276227202fc02b00be000c031807d108204a408d8065827a21ca031c83d000204d43e9405f80be02cc455405f81e605f43e3828b03b2021c406402b80ca053c02f8003005602bc0368255035e0634031406580ca031441888991136121c14c8860818b07b40388003018a05a410580f080cb07b403880f906aa085c03280fb1062226c0e8888281f70d5410b8065000601f4107888681f307b403880f91062226c48a816902ce227c033888281f3000c03e80c5917a2304062881281e3208c48a886e81d720fc00081350fa901c603888a3091a055443140e9840e0392038c8a51122229c451880d115201c411a8181114101c645480c51156007e1aa8217003e01c40e640e384f6038a028c231095e01440f7408984f20222071c12909310136026889681bf04a442440dd80021f8a03fc23100fd035600287c2819b00143eb40c1804602d63ee8001109102c612388d0814b049c42440a1840a22c200ac0a30029025e411809f10490106020884481271efc048c0011049021646e80818012215203ec169120501ee1e683b480ef0a0c0494071850601f2015c217005501b6040809080c7085c159405b86a6025a02cc1271089011e14d804704c5014e09e80a080a30e1c10380d10109010e19380dc8043008413f8148806307a4018403982ce01da010c32701bd000e0658002802f079414540038042000c01c8357002e131a01cc02101c6000e065802100b6000c01c82110432130a01cc3570016005c4474003804200e40dd821105ae016402180030f4d010e010800b00720b5c0dd821100b203c400187ed042e089c3f9403980b60292010c043004200e4108821900a2203c45080f112ae2192028c04300a2082c0d940518912010e010803904220864111800b007606dc05b813d01f100e60108357002e00e42508021016a00e406a4021804200e41ab806300a21e7c3e080f10376084411582170f8e1f4408587d5074a010c4a287ce80a30084038806300da084410b8053004203c403d810b01e203a4108821706ae22fc1d2804312ae014203dc17d115501b601080390181014e010805280c7018c010c0fb0072000c03d8211019a085c05883fb01d6001c03686c30d7e1eac01087a880db01b43dd40eb86ae09ac075848f0f5902c63d080b1125903ee0668039014a000c1088217036a24b43d1407b814a00e612f803880c707d40fb405190da03144354039841e016c406805101f6016c45388a900c6228401c80c51155018e02d88a903b6218a028c06300b60d5c00b817500b6229c02d835710c601ec028826b115903ee02d88a280c7016c03140e981b224b2071c1ff0f9901c600087f880b7016c03880b586ae086410182cd016901c607480e30016001c03840e386ae002c00387fd0492038a07cc88100da200a074c05b06ae005c0dc40e384d6217a02dc05b0006001c3cd405b80b6000c07881cf03f5033600581f880b70d5c02d826b00061e8438287ac80b7038c02d800306ae09ac07483a901b603340a140e98fea09243f3405b86ae038c135805b0006036c0f4821701d203ae124806d0fed03a63f582970925038e005835700061f94124826b0fdd0336109821705a205cc03a810d01770c040744071832e217202dc00b000e016c03840b5811e0a2a02dc35710b2005e10c805b0406005c0e44071800601c2059c21701b5027e07984b1013e02ca052c007050101de03b80cc804302ec06b80b3016a03ac052802101990376116825281ab002c0ee40c581f2045a047c1e7011d0306000882a8163035c06a87e8807b0e9c138803d04e500fe01f8858806705e41828032815f096c157402b86aa00ac0c783768133094404c4091855e0e6203ec07d040500be01780910851029e05680830265028e10f81c8812706ac0fe8187039102460c580ac811f078c00a408d843a047a043c23503a502161c586ca80fb0b1c00a40799062000c3d9407781460472038c0070f6d01b606b892c80a7014c41b4063906600043e3405f9062015e00087c480ab05ac035405380021f2a027c0071085013600388488097001c428404984320842022c0d70299010600087d8807f001c457403b81ee03cc40b403386a600ca01bc39f00f100d61d4815080670e84114402380460884070815b01a6093436580a9039a0724060824d06f500c60e4832702da052c1f9830f04cd00a600588c28043064c01d401f83c608740e440198742109c1de805f0032044c00f85a9067603fa00fc18500be006408983a1084e0ef40b0818900260104081819f0042007c12e85a906760e72010c05f0742109c1de801902260a8200fc3a1084e0d4c0c2805f03120ef40b080190226004c0198031008a01040d0817903220dbc1ad83ab07f60e7401f823f078e25b400f832507aa09b40318029041200d401b80490042012c21a83830471012e2d985bf04de04ba010c5870a9a008427240498f3a))) (q (q (ReplayFast.packedGroup 6 0x9400580170ace004c018402580c6016c009806300ea009415188cc804b018c0098075007a009c1aa802500a22222005c063003e00a4009807500160164063401f80c6007c01a4043802a0132009c0130006006e04f8015009d004e0098567003600d6013801500b9004e01a83a90ace004c025800d004e01f42b3804300a722341c988c4809700d4025801300a6159c1c980d480a700d42b38064809700d42b380130102222a01ac003013e023c06580270992233a017c2450bc1008e257805a802b018c00a80cb009601d200ac035005e018c01188470012233c039800f002a01ec4734035805e018c4468167108e002401a88ce805f008c017856700a6005a01ec3a7007900be013802f04d2132403a402f804e00bc0df403184d201d2011c02300f200c404f8866806300c402a85670096159c03b807500360a5202ac0850ace126c042856710ea00bc02a408580aa00c6018809680ab01e42b3805510cd020e03188c281030e4c46140758102009c03a80848103215406e80338102237410c81c903b200cc474407f8ace039a03bc567004d01d601788e880e3251446a40618026222a01bc13903020a441168075004d00d60398915001d00ce043805a8063001c00b40238ace01e200ec00b002d006646284a701a604840d2888d0062031c4744015874e00740ae8283108e0054050401380c60d4c0308037006a09ac009800f0066008c46d829704be0064131403384ee0024083885280270d4c01a8063002609ac0dd82d70065019606688c280c3018c00980cb044608dc04d4035806a032c00980230ace027c00b8567011e024a01ac035006f018c01840358046019c00981bb045600d4469824110e900d603380130446008c0dd822b000a01c2009c027006a004c0118031001206fc0d482611099004e0118061004600d40188013020201942c7801911a602f40734013804600d40b78171037e03840418012806b008c01b803480cb0a340d6809c80c30b5400c82bf04ca234a01bc00100c100d601182870fb100c62768023804600d401884748047008c001403580460192018c02300ca00c2011c03706a6159c01180730752163c16a8581006a09d4013800f00fe0174423812900ee105c18083d9021a239c046849911c101fe2b38031806e00bc01340238046159c0188207006e12d401340238ace008a03dc1410921008e4238483108e008c050407782ca13e40534061800a211202ec1c7118901560038826809b018c462402f898a016a007c02f00aa239400788fb02aa21fa007c04d0036071c007404d80b6017447d8061004e013402a406191ca018426288d880c30024428405d91fe01ec12f805d095e03442f0807711c9017612283550bc202fc030805d01fe080203dc07f004d0156428800911b1013600d88ff1196012e14e805a805f012c44d4027848e234442480a3004e23ac01780c111dd009e02a80270099015612388d100f60154478407b91da2124463812901c603f4248827b090e0edc1dc811d11e60afc09b829107ce10640b2840111ea0e9420a831f0561009e01380b080ab01ec475805511bd01ee01784b911de088405a405582aa21e2028c05500b500be026805111e60e9c463800f11ea0d6c424802f00e623c40458275003900be090812911e20a1401784b880a3231c03d8051112d01ee00788f5118e0294063405180a201cc478405191be003c47a805104ea037c04540518836072c0e681d9040e039406880ad0242075403d811a801f016c05a83a911be0074141800f00a1016e29680af103a20640aa88008063036c02d8030815f14b4039881f0ff601f441081df102901f603188190752032c03e401984ea006414f40a3800e225a050c0010fb502761d48271096e06c4086409b819600dc4694067813e019a04cc001108d024e2b3809f115d023e005800280f3039c0494077846a03dc1c38077071a01e203ec03d103501e643d824111ed01de43e824111f101c63f081810fb101be003885480db0274003807880d702740df40698016019e2b3801680cb027c0014063813e159c001405182ee118a017c02f078500d61a98582806300c40e440138026026c05f4015811e0052007c2c9001e023c0514021818600842f040278186178429781e901b6050c013815e803701cc1d4801b00a200d202fc22f03de07044994057871a0d9c19b841907ce0efa023c141008d01461688075017601da021c22f03ae05ec0f9403d920a05ec4844037842e0842015c299032a0902001c017000622dc015881101ee005c2c480511171000e00b802b00062252018c94b039900ae00b88a311760a74408402585a600f200bc0310056009400b817f041a10b2018c017006e00240e28031108100de45088b5053a203a018c169006100ae00b80a10056009400b8009019605d4420806b02d20712018c06b0ff100ae00b8030804b005c2638017006200dc012812d0056126c079810b008621c201bc031006e218c14c806f04c500de0e18869093603cc001812b10e500c643288a10416224a015c22d025a06044354025825a218a00bc025002e071c4524025838e005c44b820b10d1006e10b8024802f005c4188017112200ac00d889f00d2015a00dc1691276047409281230e461c8406780f501da041423f80010f8a086414584b903b2) (ReplayFast.packedGroup 4 0x159c0204009800a000c005856711ae234c02d887500020a644228487001e230c02388db004200ec11a8070800b000c0068013002a01dc2b3807506ae159c00280090f660004015807e8027000c2b3800100be016a006c003002a000c2b3800d0012004c412400d8016000c00b80770ace09d413c827d001a159c119400d8ace00344278843018e24ec09080ab015a04c405c80d1073e08ec02b884c802f159c00a808904d2210a00ac00b0ace15ca009c0bd0001001e03580071086004c013806d000e00e410c814f105a0844427804500dd004e009800b0975004e000805b045e001c12088248003004c04f80010005004e25380018002004c2b387da8027159c04c40018ace00040138019003900060f68063004e11d444a805309d6233c423805b118a00043ed8049053a00ca005c01b001601f40218017005e004a005c0630026010c00580170bc20344011400b8026005403180750016232406b802900e6036c074800e803b238c2c4805a8027010c00a80670026016c11a80f700160e1c0e984af03b223240a980d9071a009c46a828b0fc1004e00e80130ace0a22009c013005a01a42844013803a159c00588fd003a159c00588c9002600dc03a40138ace0a74284400b8026002c026801f0ace09a4474401f8016007c047803e8017)) (q (ReplayFast.packedGroup 2 0x140018009038e01da004c0050002002c00480030ace025402d400b8006159c002805b0516004412280a88013002400580030ace016c00688f901b212ba006c001000a000c2b38155012100260058003000a00042b387df02aa1efa002c003000a00240418567001a034c090811d02d2059c03088dc801b) (ReplayFast.packedGroup 0 0x3180070002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15421 : (runProg 6 (evenMask 217) (s15421,get4 s15421 0) p15421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h83 h85 h89 h110 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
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
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s15421 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R (R Z7055 u71 71) u75 75) u83 83),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,(R (R Z1920 u69 69) u97 97),Z3115,Z5560⟩,⟨⟨Z743,(R Z7357 u75 75),Z743,Z743⟩,Z2162,Z3528,Z5810⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R u112 Z2433 112),Z4913,(R Z6212 u74 74)⟩,⟨(R u32 Z1535 32),(R u55 Z2797 55),Z5309,Z6644⟩⟩,⟨⟨⟨Z262,(R (R Z7106 u71 71) u83 83),Z262,Z262⟩,Z1969,Z3179,Z5597⟩,⟨⟨(R u2 Z897 2),(R Z7512 u89 89),(R u2 Z897 2),(R u2 Z897 2)⟩,(R (R Z2237 u75 75) u99 99),Z3733,Z5857⟩,⟨Z1307,(R u113 Z2512 113),Z4973,(R Z6349 u83 83)⟩,⟨(R u96 Z1602 96),(R u113 Z2924 113),Z5381,(R (R Z6890 u71 71) u89 89)⟩⟩,⟨⟨⟨(R u2 Z470 2),(R Z7214 u74 74),(R u2 Z470 2),(R u2 Z470 2)⟩,(R u48 Z2035 48),Z3264,Z5702⟩,⟨⟨(R u68 Z1029 68),Z7560,(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2312,Z3873,(R Z6030 u71 71)⟩,⟨Z1376,Z2664,Z5053,(R Z6444 u83 83)⟩,⟨(R u2 Z1725 2),(R Z2996 u114 114),Z5423,Z6932⟩⟩,⟨⟨⟨Z628,(R (R Z7307 u75 75) u83 83),Z628,Z628⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3395,Z5750⟩,⟨⟨Z1140,(R (R Z7599 u83 83) u99 99),Z1140,Z1140⟩,(R u48 Z2351 48),Z4768,(R (R Z6118 u71 71) u83 83)⟩,⟨(R u96 Z1452 96),Z2750,Z5179,Z6568⟩,⟨Z1856,Z3048,Z5531,(R Z6965 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z7073 u71 71) u99 99),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,Z1930,Z3147,Z5565⟩,⟨⟨(R Z774 u71 71),(R (R Z7412 u83 83) u89 89),(R Z774 u71 71),(R Z774 u71 71)⟩,(R (R Z2184 u74 74) u110 110),Z3591,Z5816⟩,⟨(R u32 Z1218 32),(R u48 Z2462 48),Z4923,(R (R Z6260 u75 75) u99 99)⟩,⟨(R u96 Z1556 96),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z5332,Z6664⟩⟩,⟨⟨⟨Z293,(R (R Z7186 u74 74) u75 75),Z293,Z293⟩,(R Z1976 u110 110),(R Z3207 u110 110),Z5643⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7516 u89 89),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2249 48),Z3761,Z5864⟩,⟨Z1317,(R (R (R Z2626 u83 83) u99 99) u119 119),Z4998,Z6380⟩,⟨(R u96 Z1645 96),(R u113 Z2936 113),Z5393,(R Z6895 u71 71)⟩⟩,⟨⟨⟨Z518,(R (R Z7219 u74 74) u83 83),Z518,Z518⟩,(R u48 Z2047 48),(R u112 (R u96 Z3300 96) 112),Z5707⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R Z7583 u83 83) u89 89),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,Z2333,Z3878,Z6046⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z2675 u114 114),Z5065,(R Z6504 u89 89)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3005,Z5453,Z6949⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R Z7312 u75 75),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z2110,Z3434,Z5760⟩,⟨⟨Z1147,(R (R Z7604 u83 83) u99 99),Z1147,Z1147⟩,(R u48 Z2364 48),Z4819,(R Z6132 u71 71)⟩,⟨(R u21 Z1484 21),(R (R (R Z2757 u50 50) u53 53) u182 182),Z5192,(R Z6584 u99 99)⟩,⟨(R u68 Z1860 68),Z3054,Z5537,(R Z6987 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),(R (R Z7086 u71 71) u99 99),(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,Z1950,Z3154,Z5576⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7490 u83 83) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2189,Z3618,Z5827⟩,⟨(R u96 Z1241 96),(R u112 Z2475 112),Z4933,Z6312⟩,⟨Z1572,(R u55 Z2847 55),Z5357,Z6684⟩⟩,⟨⟨⟨Z308,(R (R Z7202 u74 74) u83 83),Z308,Z308⟩,(R u55 Z1993 55),(R u55 Z3222 55),Z5679⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z7523,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,(R u48 Z2261 48),Z3827,Z5869⟩,⟨(R Z1355 u89 89),Z2647,Z5030,(R (R Z6408 u83 83) u89 89)⟩,⟨(R u96 Z1651 96),Z2962,Z5406,(R Z6903 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R (R Z7224 u74 74) u83 83),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,(R u112 Z2061 112),Z3331,Z5734⟩,⟨⟨Z1095,(R Z7589 u83 83),Z1095,Z1095⟩,Z2338,Z3883,(R Z6066 u99 99)⟩,⟨(R u32 Z1418 32),(R Z2680 u114 114),Z5113,(R Z6524 u89 89)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z3020 u51 51) u57 57) u187 187),Z5487,Z6954⟩⟩,⟨⟨⟨Z695,(R Z7318 u75 75),Z695,Z695⟩,(R (R Z2134 u73 73) u97 97),Z3455,Z5779⟩,⟨⟨(R u21 Z1160 21),(R Z7609 u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2406 48),Z4875,(R Z6148 u71 71)⟩,⟨Z1508,Z2780,Z5228,Z6604⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3078,Z5541,(R Z7004 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R (R (R Z7098 u71 71) u83 83) u99 99),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,Z1957,Z3158,Z5582⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7494 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2204,Z3660,Z5836⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R u112 Z2484 112),Z4950,Z6328⟩,⟨(R u32 Z1582 32),(R Z2888 u119 119),Z5371,Z6712⟩⟩,⟨⟨⟨Z377,(R Z7207 u74 74),Z377,Z377⟩,(R (R Z2025 u71 71) u99 99),Z3250,Z5687⟩,⟨⟨Z989,(R Z7534 u99 99),Z989,Z989⟩,(R u112 Z2281 112),Z3860,Z5914⟩,⟨Z1362,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5041,(R Z6424 u83 83)⟩,⟨(R u96 Z1657 96),(R (R (R Z2971 u50 50) u57 57) u186 186),Z5410,(R Z6911 u74 74)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z7248 u74 74) u99 99),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,(R u112 Z2071 112),Z3339,Z5744⟩,⟨⟨(R u21 Z1105 21),(R Z7594 u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2342 u110 110),Z4743,Z6100⟩,⟨(R u32 Z1431 32),(R (R Z2731 u85 85) u119 119),Z5147,Z6540⟩,⟨Z1818,Z3042,Z5521,(R Z6961 u83 83)⟩⟩,⟨⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z7324 u75 75) u83 83),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z2145,Z3509,Z5795⟩,⟨⟨(R u55 Z1167 55),(R Z7613 u83 83),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u112 Z2428 112),Z4900,(R (R Z6170 u74 74) u75 75)⟩,⟨(R u32 Z1520 32),(R Z2785 u114 114),Z5257,Z6624⟩,⟨Z1905,Z3103,Z5550,(R (R Z7039 u71 71) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z7058 u71 71) u75 75),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,(R (R Z1922 u69 69) u97 97),Z3121,Z5562⟩,⟨⟨Z747,(R Z7398 u83 83),Z747,Z747⟩,Z2164,Z3564,Z5811⟩,⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R u112 Z2434 112),Z4915,(R Z6216 u74 74)⟩,⟨(R u96 Z1546 96),(R u55 Z2807 55),Z5329,Z6648⟩⟩,⟨⟨⟨Z267,(R (R Z7174 u74 74) u75 75),Z267,Z267⟩,(R Z1971 u110 110),Z3181,Z5605⟩,⟨⟨(R u2 Z900 2),(R (R Z7513 u89 89) u99 99),(R u2 Z900 2),(R u2 Z900 2)⟩,(R Z2238 u75 75),Z3758,Z5858⟩,⟨Z1310,(R u113 Z2515 113),Z4975,(R Z6351 u83 83)⟩,⟨(R u96 Z1607 96),(R u113 Z2927 113),Z5389,(R (R Z6892 u71 71) u99 99)⟩⟩,⟨⟨⟨Z471,(R (R (R Z7216 u74 74) u83 83) u89 89),Z471,Z471⟩,(R u48 Z2038 48),(R u48 (R u32 Z3274 32) 48),Z5704⟩,⟨⟨(R u68 Z1031 68),(R (R Z7578 u83 83) u89 89),(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z2314,Z3874,(R Z6031 u71 71)⟩,⟨Z1380,Z2671,Z5056,(R Z6448 u83 83)⟩,⟨(R u2 Z1727 2),(R Z2997 u114 114),Z5427,(R Z6933 u83 83)⟩⟩,⟨⟨⟨Z654,(R (R Z7309 u75 75) u89 89),Z654,Z654⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3397,Z5751⟩,⟨⟨(R Z1142 u85 85),(R (R Z7600 u83 83) u99 99),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2360 48),Z4776,(R (R Z6120 u71 71) u83 83)⟩,⟨(R u96 Z1458 96),Z2754,Z5183,(R Z6572 u99 99)⟩,⟨(R u68 Z1857 68),Z3049,Z5532,(R Z6970 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z7074 u71 71),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,Z1934,Z3151,Z5566⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R Z7413 u83 83),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,(R (R Z2185 u74 74) u110 110),Z3615,Z5817⟩,⟨(R u32 Z1219 32),(R u48 Z2471 48),Z4929,(R Z6272 u75 75)⟩,⟨(R u96 Z1558 96),Z2840,Z5333,Z6668⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7188 u74 74),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1977,(R Z3208 u110 110),Z5649⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7517 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2254 48),Z3762,Z5865⟩,⟨Z1329,Z2628,Z5000,Z6384⟩,⟨(R u96 Z1646 96),Z2946,Z5394,(R Z6896 u71 71)⟩⟩,⟨⟨⟨Z519,(R (R Z7220 u74 74) u83 83),Z519,Z519⟩,(R u48 Z2048 48),(R u112 (R u96 Z3306 96) 112),Z5724⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R Z7585 u83 83) u89 89),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2334,Z3880,Z6048⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z2676 u114 114),Z5067,(R Z6508 u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3006,Z5463,(R Z6950 u99 99)⟩⟩,⟨⟨⟨Z671,(R Z7314 u75 75),Z671,Z671⟩,Z2115,Z3437,Z5764⟩,⟨⟨(R u21 Z1149 21),(R Z7605 u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2401,Z4822,(R (R Z6136 u71 71) u99 99)⟩,⟨(R u21 Z1486 21),(R (R (R Z2759 u50 50) u53 53) u182 182),Z5196,(R Z6592 u99 99)⟩,⟨(R Z1865 u99 99),Z3061,Z5538,(R Z6990 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z7094 u71 71),(R u68 Z185 68),(R u68 Z185 68)⟩,Z1951,Z3155,Z5579⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7491 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2191,Z3619,Z5832⟩,⟨(R u96 Z1242 96),(R u112 Z2476 112),Z4935,(R Z6316 u99 99)⟩,⟨(R u32 Z1573 32),Z2853,Z5361,Z6688⟩⟩,⟨⟨⟨Z309,(R (R Z7204 u74 74) u89 89),Z309,Z309⟩,(R u55 Z1994 55),(R u55 Z3229 55),Z5681⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z7524,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,(R u112 Z2269 112),Z3828,Z5870⟩,⟨(R (R Z1356 u74 74) u89 89),Z2648,Z5032,(R Z6412 u83 83)⟩,⟨(R u96 Z1654 96),Z2965,Z5407,(R (R Z6904 u74 74) u83 83)⟩⟩,⟨⟨⟨Z588,(R (R Z7225 u74 74) u83 83),Z588,Z588⟩,(R u112 Z2064 112),Z3333,Z5737⟩,⟨⟨(R u21 Z1099 21),(R Z7590 u83 83),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2339,Z3885,Z6072⟩,⟨(R u32 Z1419 32),(R u113 Z2712 113),Z5114,(R Z6528 u89 89)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z3030,Z5499,Z6956⟩⟩,⟨⟨⟨Z697,(R Z7319 u75 75),Z697,Z697⟩,(R (R Z2135 u73 73) u97 97),Z3456,Z5784⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R Z7610 u83 83),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,(R u48 Z2407 48),Z4876,(R Z6152 u71 71)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z2781 u114 114),Z5231,Z6608⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3080,Z5543,Z7017⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z7099 u71 71) u83 83),Z247,Z247⟩,Z1960,Z3163,Z5583⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7498 u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2205,Z3672,Z5837⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R u112 Z2485 112),Z4951,Z6332⟩,⟨(R u96 Z1599 96),(R Z2890 u119 119),Z5372,(R (R Z6884 u71 71) u74 74)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7208 u74 74),(R Z378 u4 4),(R Z378 u4 4)⟩,(R (R Z2027 u71 71) u119 119),Z3253,Z5692⟩,⟨⟨Z993,(R Z7538 u99 99),Z993,Z993⟩,(R u112 Z2285 112),Z3861,Z5922⟩,⟨Z1371,Z2659,Z5043,(R Z6428 u83 83)⟩,⟨(R u96 Z1658 96),Z2991,Z5411,(R Z6912 u74 74)⟩⟩,⟨⟨⟨Z618,(R Z7250 u74 74),Z618,Z618⟩,(R u112 Z2073 112),Z3341,Z5747⟩,⟨⟨Z1121,(R Z7595 u83 83),Z1121,Z1121⟩,(R Z2343 u110 110),Z4751,(R (R Z6102 u71 71) u74 74)⟩,⟨(R u32 Z1432 32),Z2734,Z5164,Z6552⟩,⟨Z1821,Z3045,Z5524,(R (R Z6962 u83 83) u99 99)⟩⟩,⟨⟨⟨Z735,(R (R Z7326 u75 75) u83 83),Z735,Z735⟩,Z2146,Z3510,Z5801⟩,⟨⟨(R u55 Z1168 55),(R Z7615 u83 83),(R u55 Z1168 55),(R u55 Z1168 55)⟩,(R u112 Z2429 112),Z4904,(R Z6176 u74 74)⟩,⟨(R u32 Z1523 32),(R Z2786 u114 114),Z5285,Z6628⟩,⟨Z1911,Z3105,Z5557,(R (R (R Z7040 u71 71) u74 74) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R (R Z7059 u71 71) u75 75) u99 99),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R (R Z1923 u69 69) u97 97),(R (R (R Z3130 u53 53) u57 57) u189 189),Z5563⟩,⟨⟨Z749,Z7401,Z749,Z749⟩,Z2170,Z3572,Z5813⟩,⟨(R u32 Z1209 32),(R u112 Z2435 112),Z4920,(R Z6228 u74 74)⟩,⟨(R u96 Z1548 96),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z5330,Z6652⟩⟩,⟨⟨⟨Z287,(R (R (R Z7175 u74 74) u75 75) u83 83),Z287,Z287⟩,(R Z1972 u110 110),Z3184,Z5624⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z7514 u89 89),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,(R (R Z2240 u75 75) u99 99),Z3759,Z5859⟩,⟨Z1313,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4994,(R Z6368 u99 99)⟩,⟨(R u32 Z1636 32),(R u113 Z2930 113),Z5390,(R Z6893 u71 71)⟩⟩,⟨⟨⟨Z472,(R (R Z7217 u74 74) u83 83),Z472,Z472⟩,(R u48 Z2039 48),(R u48 (R u32 Z3280 32) 48),Z5705⟩,⟨⟨(R Z1037 u83 83),(R (R (R Z7579 u83 83) u89 89) u99 99),(R Z1037 u83 83),(R Z1037 u83 83)⟩,Z2319,Z3875,(R Z6034 u74 74)⟩,⟨Z1385,Z2672,Z5059,(R Z6496 u89 89)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z2998 u114 114),Z5429,(R Z6946 u83 83)⟩⟩,⟨⟨⟨Z660,(R Z7310 u75 75),Z660,Z660⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3432,Z5757⟩,⟨⟨(R Z1143 u85 85),(R (R Z7602 u83 83) u99 99),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u48 Z2361 48),Z4785,(R (R Z6128 u71 71) u89 89)⟩,⟨Z1466,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5187,(R Z6576 u99 99)⟩,⟨Z1858,Z3050,Z5533,(R Z6982 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),(R (R Z7084 u71 71) u89 89),(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,Z1937,Z3152,Z5571⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7414 u83 83) u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2187 u74 74) u110 110),Z3616,Z5824⟩,⟨(R u32 Z1221 32),(R u112 Z2473 112),Z4930,(R Z6292 u75 75)⟩,⟨(R u96 Z1559 96),(R u55 Z2841 55),Z5336,Z6672⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z7189 u74 74) u83 83),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u55 Z1989 55),(R Z3210 u110 110),Z5662⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7520 u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2255 48),Z3763,Z5866⟩,⟨Z1333,Z2645,Z5001,Z6398⟩,⟨(R u96 Z1647 96),Z2958,Z5396,(R Z6899 u71 71)⟩⟩,⟨⟨⟨Z522,(R (R Z7221 u74 74) u83 83),Z522,Z522⟩,(R u48 Z2050 48),(R u112 (R u96 Z3309 96) 112),Z5728⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R Z7586 u83 83) u89 89),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2335,Z3881,(R Z6050 u83 83)⟩,⟨(R (R Z1411 u75 75) u83 83),(R Z2677 u114 114),Z5074,(R Z6512 u89 89)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3009,Z5480,Z6952⟩⟩,⟨⟨⟨Z676,(R Z7315 u75 75),Z676,Z676⟩,Z2121,Z3451,Z5765⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z7606 u83 83),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,(R u48 Z2404 48),Z4848,(R Z6140 u71 71)⟩,⟨Z1489,Z2770,Z5202,(R Z6596 u99 99)⟩,⟨Z1871,Z3075,Z5539,Z6994⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R (R (R Z7096 u71 71) u83 83) u89 89),(R u68 Z186 68),(R u68 Z186 68)⟩,Z1953,Z3156,Z5580⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7492 u83 83) u99 99),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2200,Z3654,Z5833⟩,⟨(R u96 Z1245 96),(R u112 Z2481 112),Z4940,Z6320⟩,⟨(R u32 Z1576 32),Z2866,Z5362,Z6704⟩⟩,⟨⟨⟨Z310,(R Z7205 u74 74),Z310,Z310⟩,(R u55 Z1996 55),Z3234,Z5684⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z7530,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,(R u112 Z2273 112),Z3831,Z5871⟩,⟨(R Z1359 u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),Z5035,(R (R Z6416 u83 83) u99 99)⟩,⟨(R u96 Z1655 96),(R (R (R Z2968 u50 50) u57 57) u186 186),Z5408,(R Z6907 u74 74)⟩⟩,⟨⟨⟨(R Z590 u4 4),(R (R Z7226 u74 74) u83 83),(R Z590 u4 4),(R Z590 u4 4)⟩,(R u112 Z2067 112),Z3335,Z5739⟩,⟨⟨(R u21 Z1101 21),(R Z7591 u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2340,Z4734,Z6080⟩,⟨(R u32 Z1426 32),(R u113 Z2713 113),Z5132,(R Z6532 u89 89)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z3033,Z5505,Z6957⟩⟩,⟨⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z7322 u75 75) u83 83),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z2136,Z3460,Z5785⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R Z7611 u83 83),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,(R u48 Z2409 48),Z4882,(R Z6164 u71 71)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z2782 u114 114),Z5234,Z6612⟩,⟨Z1899,Z3081,Z5547,Z7020⟩⟩⟩,⟨⟨⟨⟨(R u2 Z258 2),(R (R Z7100 u71 71) u83 83),(R u2 Z258 2),(R u2 Z258 2)⟩,Z1962,Z3166,Z5585⟩,⟨⟨Z883,(R Z7499 u83 83),Z883,Z883⟩,Z2227,Z3708,Z5849⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R u112 (R Z2487 u110 110) 112),Z4971,Z6340⟩,⟨(R u96 Z1600 96),(R Z2891 u119 119),Z5374,(R (R Z6885 u71 71) u75 75)⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z7212 u74 74),(R Z379 u4 4),(R Z379 u4 4)⟩,(R (R (R Z2028 u71 71) u99 99) u119 119),Z3260,Z5698⟩,⟨⟨(R Z1015 u4 4),Z7556,(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u112 Z2287 112),Z3862,Z5946⟩,⟨Z1374,Z2662,Z5046,(R Z6432 u83 83)⟩,⟨Z1712,(R Z2993 u114 114),Z5414,(R Z6918 u75 75)⟩⟩,⟨⟨⟨Z621,(R Z7251 u74 74),Z621,Z621⟩,(R u112 Z2076 112),Z3393,Z5748⟩,⟨⟨Z1134,(R Z7596 u83 83),Z1134,Z1134⟩,(R Z2344 u110 110),Z4754,(R (R Z6108 u71 71) u75 75)⟩,⟨(R u96 Z1440 96),Z2748,Z5170,Z6560⟩,⟨Z1824,Z3046,Z5526,(R Z6963 u83 83)⟩⟩,⟨⟨⟨Z737,(R (R Z7327 u75 75) u83 83),Z737,Z737⟩,Z2156,Z3512,Z5803⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z7618 u83 83),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u112 Z2430 112),Z4907,(R (R Z6182 u74 74) u83 83)⟩,⟨(R u32 Z1532 32),(R u55 Z2795 55),Z5292,Z6632⟩,⟨(R Z1918 u97 97),Z3108,Z5558,(R (R Z7043 u71 71) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R (R Z7060 u71 71) u75 75),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,Z1924,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5564⟩,⟨⟨(R Z773 u75 75),Z7410,(R Z773 u75 75),(R Z773 u75 75)⟩,Z2176,Z3575,Z5815⟩,⟨(R u32 Z1216 32),(R u112 Z2436 112),Z4921,(R Z6232 u74 74)⟩,⟨(R u96 Z1549 96),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z5331,Z6656⟩⟩,⟨⟨⟨Z289,(R (R (R Z7179 u74 74) u75 75) u99 99),Z289,Z289⟩,(R Z1974 u110 110),Z3189,Z5628⟩,⟨⟨Z920,(R Z7515 u89 89),Z920,Z920⟩,(R u48 Z2243 48),Z3760,Z5863⟩,⟨Z1315,(R u113 Z2603 113),Z4995,Z6372⟩,⟨(R u32 Z1642 32),(R u113 Z2933 113),Z5391,(R Z6894 u71 71)⟩⟩,⟨⟨⟨(R u2 Z479 2),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u2 Z479 2),(R u2 Z479 2)⟩,(R u48 Z2041 48),(R u48 (R u32 Z3283 32) 48),Z5706⟩,⟨⟨(R u21 Z1044 21),(R (R Z7580 u83 83) u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2332,Z3876,(R Z6038 u75 75)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z2673,Z5061,(R (R Z6500 u89 89) u99 99)⟩,⟨Z1749,Z2999,Z5430,(R Z6948 u89 89)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7311 u75 75) u99 99),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3433,Z5759⟩,⟨⟨(R Z1145 u85 85),(R (R Z7603 u83 83) u99 99),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u48 Z2362 48),Z4818,(R Z6130 u71 71)⟩,⟨(R u21 Z1483 21),(R (R (R Z2756 u50 50) u53 53) u182 182),Z5189,(R Z6580 u99 99)⟩,⟨(R u68 Z1859 68),Z3052,Z5534,(R Z6985 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),(R Z7085 u71 71),(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,Z1943,Z3153,Z5574⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7446,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2188 u74 74) u110 110),Z3617,Z5825⟩,⟨(R u96 Z1238 96),(R u112 Z2474 112),Z4931,(R Z6308 u89 89)⟩,⟨(R u96 Z1560 96),(R u55 Z2846 55),Z5337,Z6680⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7192 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1990,Z3211,Z5671⟩,⟨⟨Z941,(R Z7522 u99 99),Z941,Z941⟩,(R u48 Z2259 48),Z3764,Z5867⟩,⟨(R (R Z1354 u74 74) u89 89),Z2646,Z5028,Z6400⟩,⟨(R u96 Z1649 96),Z2959,Z5402,(R Z6902 u74 74)⟩⟩,⟨⟨⟨Z531,(R (R Z7222 u74 74) u83 83),Z531,Z531⟩,(R u112 Z2058 112),(R u112 (R u96 Z3310 96) 112),Z5731⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R Z7588 u83 83) u99 99),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2336,Z3882,(R Z6058 u89 89)⟩,⟨(R u32 Z1414 32),(R Z2678 u114 114),Z5107,(R Z6516 u89 89)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z3018,Z5484,Z6953⟩⟩,⟨⟨⟨Z694,(R Z7317 u75 75),Z694,Z694⟩,(R (R Z2133 u73 73) u97 97),Z3452,Z5767⟩,⟨⟨(R u55 Z1155 55),(R Z7607 u83 83),(R u55 Z1155 55),(R u55 Z1155 55)⟩,(R u48 Z2405 48),Z4858,(R Z6144 u71 71)⟩,⟨Z1502,Z2776,Z5227,(R Z6600 u99 99)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3077,Z5540,Z6999⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z7097 u71 71) u83 83),(R u68 Z187 68),(R u68 Z187 68)⟩,Z1956,Z3157,Z5581⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7493 u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2203,Z3656,Z5834⟩,⟨Z1255,(R u112 Z2482 112),Z4946,Z6324⟩,⟨(R u32 Z1581 32),Z2878,Z5368,Z6708⟩⟩,⟨⟨⟨Z320,(R (R Z7206 u74 74) u99 99),Z320,Z320⟩,(R (R Z2024 u99 99) u119 119),Z3249,Z5686⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z7531 u99 99),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,(R u112 Z2279 112),Z3859,Z5872⟩,⟨Z1360,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5036,(R Z6420 u83 83)⟩,⟨(R u96 Z1656 96),(R (R (R Z2970 u50 50) u57 57) u186 186),Z5409,(R (R Z6908 u74 74) u99 99)⟩⟩,⟨⟨⟨(R Z591 u4 4),(R (R Z7238 u74 74) u89 89),(R Z591 u4 4),(R Z591 u4 4)⟩,(R u112 Z2070 112),Z3337,Z5743⟩,⟨⟨(R u21 Z1102 21),(R Z7592 u83 83),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2341,Z4737,Z6084⟩,⟨(R u32 Z1430 32),(R u113 Z2724 113),Z5137,(R Z6536 u99 99)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z3041,Z5508,(R (R Z6960 u83 83) u89 89)⟩⟩,⟨⟨⟨(R Z721 u110 110),(R (R (R Z7323 u75 75) u83 83) u99 99),(R Z721 u110 110),(R Z721 u110 110)⟩,Z2144,Z3463,Z5792⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z7612 u83 83),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u48 Z2411 48),Z4888,(R Z6168 u71 71)⟩,⟨(R Z1516 u85 85),(R Z2783 u114 114),Z5251,Z6620⟩,⟨Z1900,Z3092,Z5548,Z7029⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R Z7104 u71 71) u83 83),Z261,Z261⟩,Z1963,Z3167,Z5586⟩,⟨⟨(R u2 Z895 2),(R Z7500 u83 83),(R u2 Z895 2),(R u2 Z895 2)⟩,(R Z2236 u99 99),Z3710,Z5853⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R u113 Z2511 113),Z4972,Z6348⟩,⟨(R u96 Z1601 96),(R u113 Z2921 113),Z5377,(R Z6887 u71 71)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z7213 u74 74),(R Z403 u71 71),(R Z403 u71 71)⟩,Z2030,(R Z3262 u119 119),Z5701⟩,⟨⟨(R u68 Z1027 68),Z7559,(R u68 Z1027 68),(R u68 Z1027 68)⟩,Z2295,Z3863,(R Z6029 u71 71)⟩,⟨Z1375,Z2663,Z5051,(R Z6440 u83 83)⟩,⟨Z1723,(R Z2994 u114 114),Z5417,(R (R Z6919 u75 75) u83 83)⟩⟩,⟨⟨⟨Z622,(R Z7255 u74 74),Z622,Z622⟩,Z2083,Z3394,Z5749⟩,⟨⟨Z1139,(R (R Z7597 u83 83) u99 99),Z1139,Z1139⟩,(R Z2345 u110 110),Z4760,(R Z6112 u71 71)⟩,⟨(R u96 Z1451 96),Z2749,Z5171,Z6564⟩,⟨(R Z1844 u4 4),Z3047,Z5529,(R Z6964 u83 83)⟩⟩,⟨⟨⟨Z739,(R (R Z7329 u75 75) u83 83),Z739,Z739⟩,Z2159,Z3515,Z5807⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z7631 u83 83),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u112 Z2432 112),Z4909,(R (R Z6198 u74 74) u99 99)⟩,⟨(R u32 Z1534 32),(R u55 Z2796 55),Z5307,Z6636⟩,⟨(R (R Z1919 u69 69) u97 97),Z3109,Z5559,(R (R Z7045 u71 71) u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15421 ok15421)
