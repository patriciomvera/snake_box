import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s40769 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3440941) (lf 107761535320076) (lf 1204363)) (node (lf 131403519221903) (lf 7379409281792660979736) (lf 1107994367903711282) (lf 131403519221903)) (node (lf 121509793800333) (lf 9371864818334892130348) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 891790796242821134) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 3506557) (lf 135249460641806) (lf 87420906365067)) (node (lf 105015642742935) (lf 9150422813661565763608) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 9371909858729212428340) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107217) (lf 17248993398) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47282624118807) (lf 927848738104918074) (lf 882787994900512790) (lf 47282624118807)) (node (lf 1564735) (lf 9371846795140289593372) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 9298122893429356281928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 1071972167417741345) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1474728) (lf 9371657637358869921808) (lf 129756465823826) (lf 1474728)) (node (lf 47284235075655) (lf 9150666011339979096094) (lf 47284235075655) (lf 47284235075655)) (node (lf 8523604055) (lf 141303082745889) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227967) (lf 130851011411976) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 945832893065084940) (lf 40133852274697)) (node (lf 7583703085) (lf 7527028270378879615000) (lf 8707755023276515573828) (lf 7583703085)) (node (lf 7449731087) (lf 8043618181331607306286) (lf 7449731087) (lf 7449731087)) (node (lf 130307900154029) (lf 17248206870) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 963877532305375248) (lf 1107963581577969678) (lf 9346855575561)) (node (lf 3825541145) (lf 9371864807339775852568) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206611) (lf 9371864823832450269238) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867061) (lf 1071947978161569825) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774806) (lf 981897981551394894) (lf 8781541974282720559126) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 8855211861385427648542) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 8855419052257054507084) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 1157560360003092588) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112241161) (lf 7600896307069098344464) (lf 137454926381166) (lf 57727112241161)) (node (lf 57729796874309) (lf 7379517376979811090472) (lf 57729796874309) (lf 57729796874309)) (node (lf 778321) (lf 1157532865501102088) (lf 778321) (lf 778321)) (node (lf 9445881521099734106334) (lf 1107960283043086344) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 3020038157) (lf 3408215) (lf 8560235083095773691916) (lf 3020038157)) (node (lf 3624304691) (lf 7379481339386699038744) (lf 9224434994127162933316) (lf 3624304691)) (node (lf 5436465225) (lf 7896134300734210031662) (lf 5436465225) (lf 5436465225)) (node (lf 69276749652014) (lf 11141390374) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 114908697043081) (lf 981891931351760920) (lf 9224263827654508593166) (lf 114908697043081)) (node (lf 4228341811) (lf 9298140881439586730008) (lf 4228341811) (lf 4228341811)) (node (lf 65426915254343) (lf 9150503897146556252218) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664330421) (lf 141303619682354) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832607389) (lf 6420151563962208682000) (lf 115459861659686) (lf 14832607389)) (node (lf 1564861) (lf 8855256897381701435422) (lf 1564861) (lf 1564861)) (node (lf 122060556427474) (lf 9372062995410194464846) (lf 122060556427474) (lf 122060556427474)) (node (lf 9372081034555501134010) (lf 7748263089678137262088) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15637881001) (lf 9371873810140984098832) (lf 8781532975879558823974) (lf 15637881001)) (node (lf 128106595147913) (lf 9150485872852442087464) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810641) (lf 639588115115261964) (lf 1810641) (lf 1810641)) (node (lf 3457285) (lf 9224263824355973709832) (lf 3457285) (lf 3457285)))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 7231799294908138962958) (lf 112711552868493)) (node (lf 31339772796967) (lf 9150395792063801491480) (lf 9224434995226674561094) (lf 31339772796967)) (node (lf 16174948553) (lf 9371765743541136310324) (lf 16174948553) (lf 16174948553)) (node (lf 1144045712696787118) (lf 17248698450) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14295670937) (lf 1135014319085289502) (lf 115458787917846) (lf 14295670937)) (node (lf 4094074909) (lf 7895918118056491204636) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415255) (lf 9372026955618059157562) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672243) (lf 1157559257807093828) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 999903581619609750) (lf 8043483056850111528976) (lf 108864805060676) (lf 999903581619609750)) (node (lf 1614019) (lf 9371846796239801221150) (lf 1614019) (lf 1614019)) (node (lf 14832853205) (lf 9298276023513268551766) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245805) (lf 9002650693891923230728) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15906218125) (lf 6420169582758764707864) (lf 8781713119864653971494) (lf 15906218125)) (node (lf 737356) (lf 9372062974519473537064) (lf 737356) (lf 737356)) (node (lf 62129453998121) (lf 1071945231396356108) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 639588116256112652) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 106505) (lf 3522863) (lf 129751768203276) (lf 106505)) (node (lf 131404458745999) (lf 7895918115857467949080) (lf 1071972167417741362) (lf 131404458745999)) (node (lf 990906280989720716) (lf 9371909854331165917228) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1941613) (lf 1044923633766301710) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 3408255) (lf 7305658328797149446158) (lf 113810124972175)) (node (lf 855785096552431766) (lf 7600959361861928157208) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 9372062981116543303732) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 17249026170) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118208171548823) (lf 963880284506996808) (lf 1071939182068645910) (lf 118208171548823)) (node (lf 8523341883) (lf 9372026939125384740892) (lf 8523341883) (lf 8523341883)) (node (lf 8120901719) (lf 9298276015816687157320) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 1157559258746617938) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29689901285415) (lf 8043555114444149587984) (lf 137453047332946) (lf 29689901285415)) (node (lf 118211393167559) (lf 9372062969021915398174) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 141304022384673) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186097745982) (lf 747672308289945608) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92919001391241) (lf 3490121) (lf 1107962482066341900) (lf 92919001391241)) (node (lf 11879702701) (lf 8043537104443686584344) (lf 9224263857341322543172) (lf 11879702701)) (node (lf 114912858267791) (lf 7600959373956556062766) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 141297310908438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 878287699444989976) (lf 8560172033800502018062) (lf 44531361882121)) (node (lf 12416639145) (lf 8855364980474223640600) (lf 12416639145) (lf 12416639145)) (node (lf 16443416787) (lf 9371909859828724056118) (lf 16443416787) (lf 16443416787)) (node (lf 68177774944308) (lf 1157559255793827878) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 12416393367) (lf 981901280086278228) (lf 8781596017478249103382) (lf 12416393367)) (node (lf 17114325151) (lf 7379481342685233922078) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 9298239989218691383372) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 1157560360137310318) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10920940896786848227336) (lf 9371783738148436525072) (lf 882796790993535014) (lf 10920940896786848227336)) (node (lf 99135754527527676485877828) (lf 9150404808059149271080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1056861) (lf 1157533965012746248) (lf 1056861) (lf 1056861)) (node (lf 2105473) (lf 8560172030501967134728) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5167620109) (lf 3391835) (lf 9224317869750525509644) (lf 5167620109)) (node (lf 64325255864371) (lf 7895990173451506008088) (lf 9076897070334237114436) (lf 64325255864371)) (node (lf 7583965261) (lf 9371873826633658515502) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090831) (lf 2105394) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 900827138327379996) (lf 9002956941965119864846) (lf 7674638256168252833928)) (node (lf 12752224443) (lf 9298275989428408090648) (lf 12752224443) (lf 12752224443)) (node (lf 47834326425623) (lf 8855364999165921312826) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513849524) (lf 891820483057057825) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 34636696838159) (lf 7600743184681767469072) (lf 134151559610406) (lf 34636696838159)) (node (lf 2105535) (lf 7600896314765679738910) (lf 2105535) (lf 2105535)) (node (lf 137453853434066) (lf 9298122900026426048596) (lf 137453853434066) (lf 137453853434066)) (node (lf 9372076526007534436538) (lf 9076428662987640897544) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 376876) (lf 9371909838938003128336) (lf 7748524314949199642662) (lf 376876)) (node (lf 119310502109321) (lf 9371864816135868874792) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105561) (lf 9395511308) (lf 2105561) (lf 2105561)) (node (lf 3383707) (lf 9002956938666584981512) (lf 3383707) (lf 3383707)))) (node (node (node (lf 918828891648401546) (lf 3506545) (lf 8781325797102559870990) (lf 918828891648401546)) (node (lf 65424767508503) (lf 7527091320773662916632) (lf 9224471024023693590598) (lf 65424767508503)) (node (lf 50033618231379) (lf 8043681235024925491252) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946225) (lf 17248878696) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 116560313385106) (lf 927848737299611694) (lf 134150485868566) (lf 116560313385106)) (node (lf 8389107741) (lf 9297870667660967264284) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 8855355999663247949896) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 1157562556342026308) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270367) (lf 6346391609265000529936) (lf 130855037943876) (lf 270367)) (node (lf 46734412161093) (lf 9371864810638310735902) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 9298239996915272777818) (lf 14832804045) (lf 14832804045)) (node (lf 139105067180221) (lf 675614714251886600) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288719375) (lf 7379400274593406222360) (lf 945863679390810162) (lf 3288719375)) (node (lf 7315529805) (lf 9371729710346070769708) (lf 7315529805) (lf 7315529805)) (node (lf 61579698176040) (lf 675618011645919246) (lf 61579698176040) (lf 61579698176040)) (node (lf 3473693) (lf 8559928838321111941132) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1122313) (lf 3359035) (lf 137448349712396) (lf 1122313)) (node (lf 1071961176731410574) (lf 9297870665461944008728) (lf 1126027458379579442) (lf 1071961176731410574)) (node (lf 5436465223) (lf 9298276000423524368428) (lf 5436465223) (lf 5436465223)) (node (lf 68726792233005) (lf 1157554856136638478) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198697611) (lf 3539327) (lf 9002758783581515202574) (lf 113811198697611)) (node (lf 9076653869361651826838) (lf 8855337958876459368472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045651) (lf 9150422830154240180278) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1157532867514368038) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782210711) (lf 1135017070347386952) (lf 7748515298953851863062) (lf 118209782210711)) (node (lf 4228243487) (lf 6641584558137745408030) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 9150512914241415659596) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 1071984265468428392) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3624255527) (lf 8855220860888101011472) (lf 135255500439656) (lf 3624255527)) (node (lf 117661167575234) (lf 7600842277067709333544) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070879) (lf 1157503178686709768) (lf 14967070879) (lf 14967070879)) (node (lf 140204578889919) (lf 9076545756577952743432) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 92369178460297) (lf 3490125) (lf 8781532961585907662860) (lf 92369178460297)) (node (lf 11879686313) (lf 9371702677753190219800) (lf 9002956971651933814852) (lf 11879686313)) (node (lf 131406606491791) (lf 8855337970971087274030) (lf 131406606491791) (lf 131406606491791)) (node (lf 1135037413930401964) (lf 1157552657650221078) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849072136) (lf 878297595049787416) (lf 9076680867865308987406) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 7896161310237346398232) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 9298276005921082507318) (lf 14832804037) (lf 14832804037)) (node (lf 136905641320661) (lf 141300532297778) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 1144046259834699888) (lf 9076861016248450646038) (lf 1286173)) (node (lf 516145) (lf 9150368773764572102686) (lf 516145) (lf 516145)) (node (lf 8255152219) (lf 9372081008709192351820) (lf 8255152219) (lf 8255152219)) (node (lf 68177976049722) (lf 1157562559697469558) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 15637749927) (lf 8043699229632225706000) (lf 1062940778772709414) (lf 15637749927)) (node (lf 114912455614661) (lf 8043618178033072422952) (lf 114912455614661) (lf 114912455614661)) (node (lf 663585) (lf 1062938031873163272) (lf 663585) (lf 663585)) (node (lf 1056881) (lf 9076680864566774104072) (lf 1056881) (lf 1056881)))) (node (node (node (lf 86321394720907) (lf 3375457) (lf 9003083041655174840332) (lf 86321394720907)) (node (lf 1387172460931514421) (lf 9297942723055982067736) (lf 8781596043866528170054) (lf 1387172460931514421)) (node (lf 7583965201) (lf 9150666020136072118318) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485263) (lf 17248583748) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537345171) (lf 1144021518205829148) (lf 9076861011850404134926) (lf 10537345171)) (node (lf 16778756283) (lf 6346391615862070296604) (lf 16778756283) (lf 16778756283)) (node (lf 65426780905495) (lf 8043744288718243676218) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 945863679390810145) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551960982613844549654) (lf 6420169578360718196752) (lf 13288128562) (lf 10551960982613844549654)) (node (lf 2105533) (lf 9297996769550045495326) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 9372026969911710318676) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084797) (lf 6124958618387998687240) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7315267629) (lf 9298239956233342550032) (lf 9076689888258703278118) (lf 7315267629)) (node (lf 7969930299079227113608) (lf 7896161319033439420456) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445732885817342951584) (lf 747686058225090572) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457297) (lf 9076842994153359736840) (lf 3457297) (lf 3457297)))) (node (node (node (lf 25840603766799) (lf 3449251) (lf 9529868302) (lf 25840603766799)) (node (lf 65424633258023) (lf 8043600154838469885976) (lf 9076861061328427384936) (lf 65424633258023)) (node (lf 6040502355) (lf 7896125296833490157620) (lf 6040502355) (lf 6040502355)) (node (lf 62129722695729) (lf 15973228654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30238650343447) (lf 1135014320561684532) (lf 7305658333195195957270) (lf 30238650343447)) (node (lf 16980091067) (lf 7527046286976412385308) (lf 16980091067) (lf 16980091067)) (node (lf 122609976533143) (lf 8855365006862502707272) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 1157554859894734918) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319071) (lf 7379409277394614468624) (lf 115462009143366) (lf 1319071)) (node (lf 46184589230149) (lf 9298086841542593069086) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832738461) (lf 9372081016405773746266) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 9076473698983914684424) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7449468967) (lf 8043483061248158040088) (lf 1098986069003108402) (lf 7449468967)) (node (lf 7315628109) (lf 8043618180232095678508) (lf 7315628109) (lf 7315628109)) (node (lf 132506789159081) (lf 10805690382) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 82472767504396) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 2751668233) (lf 3440961) (lf 8560036924712169029644) (lf 2751668233)) (node (lf 3288719377) (lf 6641584554839210524696) (lf 1108016358136594482) (lf 3288719377)) (node (lf 7449731143) (lf 8855256906177794457646) (lf 7449731143) (lf 7449731143)) (node (lf 68177036410924) (lf 1157559254183215118) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 927837190414786698) (lf 878304191582781456) (lf 891790796242960398) (lf 927837190414786698)) (node (lf 3825655833) (lf 7600977376260437671960) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 7896107283534492270646) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846315731) (lf 1157540564095877158) (lf 16846315731) (lf 16846315731))) (node (node (lf 963870386419859607) (lf 981896882039767116) (lf 9002893895968383074326) (lf 963870386419859607)) (node (lf 12819325103) (lf 9150341752166807830558) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 9298113888429124780108) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554777) (lf 1157562558757945448) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12215189671) (lf 6863008529720864587792) (lf 135255768875116) (lf 12215189671)) (node (lf 40136939708425) (lf 6715425583125804515368) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587343) (lf 747672307484598280) (lf 17114587343) (lf 17114587343)) (node (lf 140204310388959) (lf 945830694041829384) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 900812294652559497) (lf 3539279) (lf 7748524300655548481548) (lf 900812294652559497)) (node (lf 16174686377) (lf 9371720692151699734552) (lf 9076843027138708570180) (lf 16174686377)) (node (lf 1071978771065200782) (lf 8043699246124900122670) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69826572574767) (lf 1107974029086474262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059469) (lf 900827138058944536) (lf 8707754993589701623822) (lf 114908697059469)) (node (lf 16711622809) (lf 8043744270026546003992) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 9150485882748046737466) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 141303082745906) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020239958028) (lf 5756068777307456864272) (lf 9224480004834669281302) (lf 10478164998020239958028)) (node (lf 466993) (lf 7379508364282998194206) (lf 466993) (lf 466993)) (node (lf 12765696389844770185298) (lf 9371927887421373104206) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067163867) (lf 6124949611188743929864) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 128104447402121) (lf 8043708236831480463376) (lf 1125991174495420454) (lf 128104447402121)) (node (lf 128107132035271) (lf 7600959370658021179432) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827025) (lf 1157555955245629448) (lf 1827025) (lf 1827025)) (node (lf 2105585) (lf 8707754990291166740488) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112710479093899) (lf 3490145) (lf 9224479999337111142412) (lf 112710479093899)) (node (lf 16443220149) (lf 7527082313574408159256) (lf 8781695123058330501190) (lf 16443220149)) (node (lf 14027448465) (lf 9372062977818008420398) (lf 14027448465) (lf 14027448465)) (node (lf 1144046262788374734) (lf 17248600134) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295474323) (lf 927848736225869854) (lf 91269531746326) (lf 14295474323)) (node (lf 4094124077) (lf 7379409283991684235292) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748167) (lf 9150566947541339553850) (lf 119311441748167) (lf 119311441748167)) (node (lf 69277286588470) (lf 1044942876494856260) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 122606218043535) (lf 7526974222785304559632) (lf 15972810802) (lf 122606218043535)) (node (lf 1450145) (lf 7822320294045380313118) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 9371927891819419615318) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 7748272096877392019464) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11879686285) (lf 9372080975723843518480) (lf 9002956955159259398182) (lf 11879686285)) (node (lf 8560262142083443753096) (lf 9371927866530652176424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16242262210) (lf 1157533965281181708) (lf 16242262210) (lf 16242262210)) (node (lf 3408153) (lf 9076870015751124008968) (lf 3408153) (lf 3408153)))) (node (node (node (lf 25290780835855) (lf 3391869) (lf 127552879132686) (lf 25290780835855)) (node (lf 65424633159703) (lf 7379535382582227583000) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361361107) (lf 8855364995867386429492) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991998988336) (lf 16375881844) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 29688827412503) (lf 963877534855512118) (lf 8781397859094644441110) (lf 29688827412503)) (node (lf 12684992669) (lf 9371765730346996776988) (lf 12684992669) (lf 12684992669)) (node (lf 8191327264458147414166) (lf 9298113886230101524552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050661371592886) (lf 1157560357452955718) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12148121769) (lf 8043492064049366286352) (lf 134153707094086) (lf 12148121769)) (node (lf 116561655931074) (lf 8855419026968287068190) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376087631) (lf 9372081032898448162936) (lf 6376087631) (lf 6376087631)) (node (lf 69827243728991) (lf 108860778528776) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 61026049777679) (lf 6420178589958019465240) (lf 1044943972181000242) (lf 61026049777679)) (node (lf 130306155323589) (lf 8043699245025388494892) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957033337000) (lf 1157516373229092878) (lf 131957033337000) (lf 131957033337000)) (node (lf 3457321) (lf 8781325796003048243212) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1597579) (lf 3457325) (lf 108861046964236) (lf 1597579)) (node (lf 105015105872015) (lf 7526983234382605828120) (lf 1126008766681628722) (lf 105015105872015)) (node (lf 130305886822541) (lf 8855364991469339918380) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 891801246435426318) (lf 16846266603) (lf 16846266603))) (node (node (lf 96216999387275) (lf 3539325) (lf 137448483930126) (lf 96216999387275)) (node (lf 135802505322663) (lf 9297996766251510611992) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929188018558074372242) (lf 9298140896832749518900) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074417) (lf 16778215457) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615582834835) (lf 981891933633462330) (lf 945838390623223830) (lf 100615582834835)) (node (lf 4228341815) (lf 9371864809538799108124) (lf 4228341815) (lf 4228341815)) (node (lf 1777753) (lf 9371909869724328706120) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 1071972170840522834) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1474732) (lf 6420223621556246741008) (lf 130855977467986) (lf 1474732)) (node (lf 5235081287) (lf 9298239963929923944478) (lf 5235081287) (lf 5235081287)) (node (lf 6376054815) (lf 141303216980001) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634747998) (lf 134149546344456) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 1044912086343630860) (lf 40134926016521)) (node (lf 3288670225) (lf 7600815246673852039192) (lf 8781541999571487998020) (lf 3288670225)) (node (lf 61028197523471) (lf 8855274920576303972398) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 747686058896179222) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898509) (lf 981891930814890000) (lf 1125977980355887118) (lf 44531361898509)) (node (lf 8120639529) (lf 7822347312344609701912) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 9371873831031705026614) (lf 14832804051) (lf 14832804051)) (node (lf 66528305913909) (lf 1071947981584711718) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210760) (lf 1117005970372755534) (lf 9002902903167637831702) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 9297933719155262193694) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 9298140910026889052236) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 1157562559026380908) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57728185999369) (lf 7896044212248988041232) (lf 135256305746036) (lf 57728185999369)) (node (lf 57730333745221) (lf 7600878305864728363048) (lf 57730333745221) (lf 57730333745221)) (node (lf 778273) (lf 891787497707937800) (lf 778273) (lf 778273)) (node (lf 9445881521099733975230) (lf 1125974681821003784) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 24740957921293) (lf 3424599) (lf 8707809035685718540300) (lf 24740957921293)) (node (lf 3892740147) (lf 7527055291976643887128) (lf 9003083072441500418116) (lf 3892740147)) (node (lf 7583965263) (lf 8855364992568851546158) (lf 7583965263) (lf 7583965263)) (node (lf 61580100878382) (lf 11141128230) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 7674566190327676371080) (lf 878288799225069596) (lf 8560235084195285319694) (lf 7674566190327676371080)) (node (lf 8254906427) (lf 9371927857734559154200) (lf 8254906427) (lf 8254906427)) (node (lf 65427317907539) (lf 9298077849736501100602) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982863572) (lf 135250735710258) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121508719730829) (lf 6715299469142098378768) (lf 127554489745446) (lf 121508719730829)) (node (lf 1564857) (lf 9297978755151535980574) (lf 1564857) (lf 1564857)) (node (lf 1126021967399051474) (lf 9372081009808703979598) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9372081034555501002938) (lf 8559919828922833928200) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 15637749897) (lf 7896161305839299887120) (lf 9002893904764476096550) (lf 15637749897)) (node (lf 128107132035269) (lf 9298059825442386935848) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105565) (lf 725157614727577612) (lf 2105565) (lf 2105565)) (node (lf 3482023) (lf 8560235080896750436360) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 3441009) (lf 7305586271203111387150) (lf 112711552966797)) (node (lf 31339772796951) (lf 9371756720948718764056) (lf 9003083073541012045894) (lf 31339772796951)) (node (lf 14027399313) (lf 7527172400960118521908) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 15570108449) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 900827139132686376) (lf 127553416003606) (lf 14295670941)) (node (lf 8389107765) (lf 8043492070646436053020) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 9298276008120105762874) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775538359) (lf 1157560357318737988) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 999903581619609742) (lf 8855139796094808195088) (lf 115461874925636) (lf 999903581619609742)) (node (lf 1630403) (lf 8855355976573503766558) (lf 1630403) (lf 1630403)) (node (lf 14832853197) (lf 9372062999808240975958) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245789) (lf 9076437670186895654920) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1062952877965025420) (lf 6641530511643681980440) (lf 9076870032243798425638) (lf 1062952877965025420)) (node (lf 737358) (lf 9372080988917983051816) (lf 737358) (lf 737358)) (node (lf 66527500509225) (lf 1157555955514064908) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 7231763265011608305676) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 565257) (lf 3391797) (lf 130851279847436) (lf 565257)) (node (lf 855780697969049742) (lf 8043492068447412797464) (lf 1098993765584617522) (lf 855780697969049742)) (node (lf 1062970472298815628) (lf 9298140892434703007788) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727060930637) (lf 1157552657113350158) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198713999) (lf 3441023) (lf 7748380186566983991310) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 7822320290746845429784) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48933972369477) (lf 9372080995515052818484) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464106941382832) (lf 141298384650278) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782161559) (lf 981894683016511560) (lf 1107967979624480790) (lf 118209782161559)) (node (lf 4228309039) (lf 9372062967922403770396) (lf 4228309039) (lf 4228309039)) (node (lf 5973401625) (lf 9372062992111659581512) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077753) (lf 1157560358258262098) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29689901285415) (lf 9371720687753653223440) (lf 129757942218856) (lf 29689901285415)) (node (lf 963883583378350274) (lf 9372080983420424912926) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070935) (lf 725156514947497992) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711701987074490430) (lf 7748380183268449107976) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187435657) (lf 3539273) (lf 7305793435686459179020) (lf 110511187435657)) (node (lf 11879702697) (lf 8855193843688383250456) (lf 8560235113882099269700) (lf 11879702697)) (node (lf 131406606491847) (lf 7822320302841473335342) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039063399416012) (lf 882787994900373526) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44533509398537) (lf 878288798956634136) (lf 8707745986390446866446) (lf 44533509398537)) (node (lf 12416639129) (lf 9150512885654113337368) (lf 12416639129) (lf 12416639129)) (node (lf 14564368581) (lf 9298140897932261146678) (lf 14564368581) (lf 14564368581)) (node (lf 65978550091828) (lf 1157560355305472038) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 119307280507017) (lf 981902379597906006) (lf 9076743922658138800150) (lf 119307280507017)) (node (lf 9371806279240076607646) (lf 7600842271570151194654) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711884953) (lf 9372026965513663807564) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 1157562559160598638) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11879653543) (lf 7600959357463881646096) (lf 891803990382493734) (lf 11879653543)) (node (lf 99135164195684672269221896) (lf 9371765736944066543656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761889) (lf 1157540562082611208) (lf 761889) (lf 761889)) (node (lf 1056895) (lf 8707745983091911983112) (lf 1056895) (lf 1056895)))) (node (node (node (lf 5167751181) (lf 3473755) (lf 8781695091172493295628) (lf 5167751181)) (node (lf 64325524299827) (lf 8043564126041450856472) (lf 9224480030123436720196) (lf 64325524299827)) (node (lf 5436448785) (lf 9150566940944269787182) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735759) (lf 13153894433) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237139) (lf 963877533110681628) (lf 9076743918260092289038) (lf 1237139)) (node (lf 137451705696443) (lf 9372062965723380514840) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003799) (lf 9298086856935755857978) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982617780) (lf 891820489163980868) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 52228882882575) (lf 8043465042451602014224) (lf 135251071254566) (lf 52228882882575)) (node (lf 1548473) (lf 8043618172535514284062) (lf 1548473) (lf 1548473)) (node (lf 1810525) (lf 9371909876321398472788) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9224002615577585745928) (lf 2072701) (lf 2072701))) (node (node (lf 475180) (lf 9298140877041540218896) (lf 8560181054193896308774) (lf 475180)) (node (lf 128106595131529) (lf 8855364989270316662824) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777825) (lf 10805673996) (lf 1777825) (lf 1777825)) (node (lf 3375377) (lf 9076743914961557405704) (lf 3375377) (lf 3375377)))) (node (node (node (lf 918828892453707914) (lf 3539313) (lf 9076473702282449567758) (lf 918828892453707914)) (node (lf 34638307680279) (lf 7600878297068635340824) (lf 9224480031222948347974) (lf 34638307680279)) (node (lf 49483795300435) (lf 9298059832039456702516) (lf 49483795300435) (lf 49483795300435)) (node (lf 62129856913489) (lf 15839010924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116560313417874) (lf 963877534318641198) (lf 135249997512726) (lf 116560313417874)) (node (lf 12685107381) (lf 9371657643955939688476) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 9150503904843137646664) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 1044943976006484038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270365) (lf 6420178585559972954128) (lf 134153572876356) (lf 270365)) (node (lf 5167980613) (lf 8043708244528061857822) (lf 5167980613) (lf 5167980613)) (node (lf 16980353237) (lf 9372026973210245202010) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 7231799291609604079624) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7449485359) (lf 7526974227183351070744) (lf 1044942872669356082) (lf 7449485359)) (node (lf 6241755205) (lf 9371756731943835041836) (lf 6241755205) (lf 6241755205)) (node (lf 65977744687144) (lf 725162012908371982) (lf 65977744687144) (lf 65977744687144)) (node (lf 3490077) (lf 8781289767206029213708) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1677860873) (lf 3391803) (lf 747674507313201164) (lf 1677860873)) (node (lf 8781505959783715618958) (lf 9371657641756916432920) (lf 1108015258624950322) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 9372062976718496792620) (lf 7449747535) (lf 7449747535)) (node (lf 68177238007884) (lf 1071934784021995534) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 113811198828687) (lf 878285499884830736) (lf 9076545759876487626766) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 9150485864056349065240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327135158341) (lf 9297996782744185028662) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 891803990382395425) (lf 16443662547) (lf 16443662547))) (node (node (lf 819742003801809042) (lf 1144024269602144328) (lf 8560172038198548529174) (lf 819742003801809042)) (node (lf 8523341871) (lf 6715371534432717832222) (lf 8523341871) (lf 8523341871)) (node (lf 8120901705) (lf 9298086866831360507980) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 1157555961688080488) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059377319) (lf 9150368766067990708240) (lf 137454523727976) (lf 100617059377319)) (node (lf 117661570228418) (lf 8855220874082240544808) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967038159) (lf 1157507576733286408) (lf 14967038159) (lf 14967038159)) (node (lf 140204578824415) (lf 9224119709167897591816) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 109961364504713) (lf 3359055) (lf 9002893890470824935436) (lf 109961364504713)) (node (lf 11879686289) (lf 6420241640352802766872) (lf 9076743947946906239044) (lf 11879686289)) (node (lf 1071978771065200838) (lf 9150485876150976970798) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1135039063399170220) (lf 1157554856673509398) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 878300893584719896) (lf 9224254820455253835790) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 8043735262827291246616) (lf 16711622837) (lf 16711622837)) (node (lf 16443482325) (lf 9372062982216054931510) (lf 16443482325) (lf 16443482325)) (node (lf 136905641320629) (lf 115459526115378) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279055281669775372) (lf 1135043458626453624) (lf 9224434968838395494422) (lf 1279055281669775372)) (node (lf 516129) (lf 9297942726354516951070) (lf 516129) (lf 516129)) (node (lf 6376087635) (lf 8855401038958056620110) (lf 6376087635) (lf 6376087635)) (node (lf 69277487677498) (lf 5239505895649074839560) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 97318121824393) (lf 9150503874056812068880) (lf 1071947978161668134) (lf 97318121824393)) (node (lf 119310502125765) (lf 9297996775047603634216) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 1157554855733985288) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105599) (lf 9224254817156718952456) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95117487743115) (lf 3408225) (lf 9076870017950147264524) (lf 95117487743115)) (node (lf 1515701) (lf 9371729699350954491928) (lf 9002956972751445442630) (lf 1515701)) (node (lf 14027448525) (lf 9298239972726016966702) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485231) (lf 13288128545) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147957907) (lf 878297595452440606) (lf 9076870019049658892302) (lf 12147957907)) (node (lf 16778772667) (lf 6420178592157042720796) (lf 16778772667) (lf 16778772667)) (node (lf 103366625961301253300994070) (lf 9298122885732774887482) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440148023) (lf 945863684692525124) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960982613844549646) (lf 6715317483540607893520) (lf 14093533234) (lf 10551960982613844549646)) (node (lf 1515697) (lf 9371783745845017919518) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 9372062998708729348180) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 639585917232857096) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7315365933) (lf 9372026932528314974224) (lf 9224263840848648126502) (lf 7315365933)) (node (lf 8560226109437932765320) (lf 8043744278822639026216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 88520081686540) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 8781713103371979554824) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43432789811215) (lf 3473785) (lf 107761669537806) (lf 43432789811215)) (node (lf 65424633258007) (lf 9150404799263056248856) (lf 9076897090125446414440) (lf 65424633258007)) (node (lf 120410953392339) (lf 8043699249423435006004) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722499121) (lf 15972966510) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47830836387863) (lf 1144021519816441908) (lf 7748380190965030502422) (lf 47830836387863)) (node (lf 12685058221) (lf 8043555121041219354652) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068439) (lf 9150512912042392404040) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371822294) (lf 1071965573770756166) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1319069) (lf 7526983229984559317008) (lf 127556637229126) (lf 1319069)) (node (lf 117111747322053) (lf 7896161313535881281566) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 9298276037806919712880) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 91268592222216) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4228243471) (lf 9371648634557661675544) (lf 1107993268392067122) (lf 4228243471)) (node (lf 7315496973) (lf 7527172396562072010796) (lf 7315496973) (lf 7315496973)) (node (lf 136904835670185) (lf 9530515470) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522847) (lf 6124994649384040972300) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 4899151881) (lf 3473729) (lf 8781397853597086302220) (lf 4899151881)) (node (lf 7583703087) (lf 6715371531134182948888) (lf 1126034055449444402) (lf 7583703087)) (node (lf 5302181903) (lf 9150404811357684154414) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091627) (lf 1157560353694859278) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927837191354318991) (lf 900827137522073616) (lf 945833992576712718) (lf 927837191354318991)) (node (lf 8120639543) (lf 8043699234030272217112) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 9150485880549023481910) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126035163149394130) (lf 1157552658723962918) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 963870386419851410) (lf 1135019269370642508) (lf 9076680872263355498518) (lf 963870386419851410)) (node (lf 12819325087) (lf 6862963501421172195358) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 9371900864724097204300) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 1071986464491683948) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12215238823) (lf 7896026197850478526480) (lf 137454792163436) (lf 12215238823)) (node (lf 57729796874311) (lf 7379508369780556333096) (lf 57729796874311) (lf 57729796874311)) (node (lf 14966972575) (lf 1157516372826439688) (lf 14966972575) (lf 14966972575)) (node (lf 140204310388927) (lf 1044909887320375304) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9597722763) (lf 3391829) (lf 8707754992490189996044) (lf 9597722763)) (node (lf 16174686353) (lf 6641611576436974796824) (lf 9224416979728653418564) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 8855355985369596788782) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 1157560354231730198) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97316511015049) (lf 918841536568459288) (lf 8781541969884674048014) (lf 97316511015049)) (node (lf 1531963) (lf 9150548914451132366872) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 9298059835337991585850) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028053) (lf 130849266090017) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958028) (lf 5829855753602429288464) (lf 11140481062) (lf 10478164998020239958028)) (node (lf 466977) (lf 7527082316872943042590) (lf 466977) (lf 466977)) (node (lf 138003542139091) (lf 9150666037728258162766) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578857179) (lf 630578717978099720) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 11879653513) (lf 8855364976076177129488) (lf 7305793449980110340134) (lf 11879653513)) (node (lf 114912455614601) (lf 7822320299542938452008) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 1157559253780561928) (lf 2105567) (lf 2105567)) (node (lf 3391749) (lf 8781541966586139164680) (lf 3391749) (lf 3391749)))) (node (node (node (lf 112711552835723) (lf 3514795) (lf 82472901722126) (lf 112711552835723)) (node (lf 16443220149) (lf 7600869289869380583448) (lf 8781713137456840015942) (lf 16443220149)) (node (lf 14027432137) (lf 9372080992216517935150) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374702) (lf 14093533217) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14295670931) (lf 963877533244899358) (lf 10066739222) (lf 14295670931)) (node (lf 4094124061) (lf 7526983236581629083676) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748119) (lf 9298140900131284402234) (lf 119311441748119) (lf 119311441748119)) (node (lf 567519531733008438) (lf 1157552660737228868) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 122608365592719) (lf 7600761199080276983824) (lf 16375513138) (lf 122608365592719)) (node (lf 2105521) (lf 7896107270340352737310) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 9150666042126304673878) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 8559928836122088685576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15906250925) (lf 5829873772398985314328) (lf 9076743931454231822374) (lf 15906250925)) (node (lf 6107553869) (lf 9298239969427482083368) (lf 6107553869) (lf 6107553869)) (node (lf 1908841) (lf 1157540562351046668) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 9076897037348888281096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42882966880271) (lf 3416479) (lf 129751902421006) (lf 42882966880271)) (node (lf 93696104730989123407757334) (lf 7600896311467144855576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361377491) (lf 9371873829932193398836) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991730552880) (lf 17248977012) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47281013456919) (lf 1135014320695902262) (lf 9002758787979561713686) (lf 47281013456919)) (node (lf 16980091053) (lf 7527109337371195686940) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571222) (lf 9371900862525073948744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280234678) (lf 1157562556476244038) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12081004712) (lf 8855148803294062952464) (lf 135253218738246) (lf 12081004712)) (node (lf 116561924366530) (lf 9150566932148176764958) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523604059) (lf 1319041) (lf 8523604059) (lf 8523604059)) (node (lf 69827243663455) (lf 115457848393736) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 91277957943850287122137102) (lf 6641539518842936737816) (lf 1062958370958917682) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 8855355984270085161004) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355079848104) (lf 882783596853862414) (lf 136355079848104) (lf 136355079848104)) (node (lf 3506473) (lf 9076473701182937939980) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 1597587) (lf 3506477) (lf 115458116829196) (lf 1597587)) (node (lf 131404458746023) (lf 7600770210677578252312) (lf 1044950569250865202) (lf 131404458746023)) (node (lf 130306960629901) (lf 9371873825534146887724) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 1157533965415399438) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431691) (lf 3359103) (lf 747675606824828942) (lf 113809185431691)) (node (lf 135802505322647) (lf 9371783742546483036184) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206032956583854226) (lf 9371927873127721943092) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507057856689) (lf 16778535034) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118207768879251) (lf 918844288233209928) (lf 1044917583901769750) (lf 118207768879251)) (node (lf 4228341807) (lf 7896161312436369653788) (lf 4228341807) (lf 4228341807)) (node (lf 5973401685) (lf 9298239987019668127816) (lf 5973401685) (lf 5973401685)) (node (lf 66528440295513) (lf 1071972168693039186) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1368103) (lf 6715371526736136437776) (lf 134154512400466) (lf 1368103)) (node (lf 5771952199) (lf 9372026940224896368670) (lf 5771952199) (lf 5771952199)) (node (lf 8523604047) (lf 141303619682337) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747966) (lf 135249057988616) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 1071933684510507020) (lf 40134926082057)) (node (lf 7583703081) (lf 7822176175558769311768) (lf 9002902928456405270596) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 9297996778346138517550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091565) (lf 1157516373765963798) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 1135014318145765392) (lf 7305793436785970806798) (lf 26939175854089)) (node (lf 8120639513) (lf 7896134288639582126104) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 9371900852629469298742) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 1157555957258895398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028833030774792) (lf 1144027568137027662) (lf 9076689879462610255894) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 9371720695450234617886) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 9371927886321861476428) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 1099009158747635745) (lf 2056315) (lf 2056315))) (node (node (lf 10920724719606218145800) (lf 8043618164838932889616) (lf 137455329034356) (lf 10920724719606218145800)) (node (lf 57729259970569) (lf 7822239234749645635624) (lf 57729259970569) (lf 57729259970569)) (node (lf 761945) (lf 891801246032773128) (lf 761945) (lf 761945)) (node (lf 9445881521099197104318) (lf 7305793433487435923464) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 42333143965709) (lf 3473751) (lf 8781596011980690964492) (lf 42333143965709)) (node (lf 3892756531) (lf 7600842268271616311320) (lf 9076870048736472842308) (lf 3892756531)) (node (lf 5436465169) (lf 9150512897748741242926) (lf 5436465169) (lf 5436465169)) (node (lf 69276682272814) (lf 17248337958) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7674638256168252850316) (lf 878300893853155356) (lf 8707809036785230168078) (lf 7674638256168252850316)) (node (lf 8254873651) (lf 9150666008041444212760) (lf 8254873651) (lf 8254873651)) (node (lf 52232641470487) (lf 9371864826031473524794) (lf 52232641470487) (lf 52232641470487)) (node (lf 1135043461982863540) (lf 141303753916466) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 990895282853224588) (lf 6862873421732043227152) (lf 129753513033766) (lf 990895282853224588)) (node (lf 1564849) (lf 9371765731446508404766) (lf 1564849) (lf 1564849)) (node (lf 137453853442267) (lf 8043744303011894837332) (lf 137453853442267) (lf 137453853442267)) (node (lf 9372081034554964132026) (lf 8781280757807751200776) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8560118009301034123400) (lf 9298113855443775946768) (lf 9076680881059448520742) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 9371846801737359360040) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810593) (lf 675616912134291468) (lf 1810593) (lf 1810593)) (node (lf 3514795) (lf 8707809033486695284744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 774704907479523466) (lf 3457393) (lf 7748308128972945932302) (lf 774704907479523466)) (node (lf 65424767508531) (lf 6863008534118911098904) (lf 9076870049835984470086) (lf 65424767508531)) (node (lf 16174948497) (lf 7822320306140008218676) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 15570575464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966516727954) (lf 900827139535339566) (lf 129752439291926) (lf 98966516727954)) (node (lf 4094009373) (lf 8855148809891132719132) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 9372062984415078187066) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672215) (lf 1126007667169984545) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843072142) (lf 9297861653864642740240) (lf 127556503011396) (lf 8191210140627843072142)) (node (lf 1728707) (lf 9150503881753393463326) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 9372081014206750490710) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 9224011622776840503304) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1433647) (lf 6715317487938654404632) (lf 9224443984833743274022) (lf 1433647)) (node (lf 1679437) (lf 7600842279266732589100) (lf 1679437) (lf 1679437)) (node (lf 65978214719560) (lf 1157559254048997388) (lf 65978214719560) (lf 65978214719560)) (node (lf 3391773) (lf 7305550241306580729868) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 565261) (lf 3424565) (lf 134149814779916) (lf 565261)) (node (lf 1071961176731410598) (lf 8855148807692109463576) (lf 1108000964973576242) (lf 1071961176731410598)) (node (lf 8707854109071898083468) (lf 9150666019036560490540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 1062927584633036814) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3473791) (lf 8560036925811680657422) (lf 96217938911371)) (node (lf 1107989974287310998) (lf 7896107267041817853976) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327403610195) (lf 7379535399074901999670) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445818463007429755056) (lf 882796790993436705) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 100615985488019) (lf 1080973874818842696) (lf 1125982378402398230) (lf 100615985488019)) (node (lf 4228309023) (lf 9372080982320913285148) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 9372081006510169096264) (lf 5973385289) (lf 5973385289)) (node (lf 66528305946681) (lf 1157562557281550418) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3087335463) (lf 7379481334988652527632) (lf 130857453863016) (lf 3087335463)) (node (lf 963883583378350274) (lf 6641611585233067819048) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070927) (lf 1157502079175065608) (lf 14967070927) (lf 14967070927)) (node (lf 140204578889967) (lf 8781397851398063046664) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 110512261177481) (lf 3391821) (lf 7748515293456293724172) (lf 110512261177481)) (node (lf 11879702673) (lf 9150341748868272947224) (lf 8707809066472044118084) (lf 11879702673)) (node (lf 122609439662223) (lf 7896107279136445759534) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063399415980) (lf 1157532866440626198) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 82208726765350394861289480) (lf 878294296514854936) (lf 8781532962685419290638) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 9298086838244058185752) (lf 16711622839) (lf 16711622839)) (node (lf 16443449557) (lf 9150666024534118629430) (lf 16443449557) (lf 16443449557)) (node (lf 68177573347380) (lf 1157562554328760358) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 14563877001) (lf 1135024766928781398) (lf 9224317875248083648534) (lf 14563877001)) (node (lf 516157) (lf 8043564129339985739806) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 9298276018015710412876) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 1157560360539963508) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12416524455) (lf 7822320286348798918672) (lf 945847186716246054) (lf 12416524455)) (node (lf 99135754527527676485877768) (lf 7379535391378320605224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729169) (lf 1044923633363648520) (lf 729169) (lf 729169)) (node (lf 1056893) (lf 8781532959386884407304) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42334217805837) (lf 3490139) (lf 9076842996352382992396) (lf 42334217805837)) (node (lf 1387141674337476658) (lf 8855220865286147522584) (lf 8560235114981610897478) (lf 1387141674337476658)) (node (lf 7583965257) (lf 9298140893534214635566) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 13154656324) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1728659) (lf 981891931620196380) (lf 8781695092272004923406) (lf 1728659)) (node (lf 137451705696443) (lf 9372080980121890029592) (lf 137451705696443) (lf 137451705696443)) (node (lf 65427317907527) (lf 9371873833230728282170) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 891820487016497220) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431767) (lf 9371630615761105649680) (lf 137450094542886) (lf 52231030431767)) (node (lf 1548465) (lf 8855274911780210950174) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 9298140914424935563348) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 5534662808028219293704) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 475182) (lf 9371927853336512643088) (lf 8707755006783841157158) (lf 475182)) (node (lf 128107132035209) (lf 9150512894450206359592) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105553) (lf 9396297740) (lf 2105553) (lf 2105553)) (node (lf 3408145) (lf 9224317867551502254088) (lf 3408145) (lf 3408145)))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 9224047654872394416142) (lf 918828892453732493)) (node (lf 65425170161715) (lf 7822239225953552613400) (lf 8781695129655400267858) (lf 65425170161715)) (node (lf 5772050515) (lf 9371846808334429126708) (lf 5772050515) (lf 5772050515)) (node (lf 62129856913457) (lf 17248911468) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116560313417880) (lf 981891932828155950) (lf 137449020801046) (lf 116560313417880)) (node (lf 12685107373) (lf 6420223628153316507676) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164759) (lf 9298077857433082495048) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 1157552660871446598) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270361) (lf 6641539514444890226704) (lf 135253084520516) (lf 270361)) (node (lf 5704851525) (lf 8855364983772758523934) (lf 5704851525) (lf 5704851525)) (node (lf 14832803997) (lf 9298276025712291807322) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131196) (lf 7305586267904576503816) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4228243495) (lf 7600761203478323494936) (lf 1062957271447273522) (lf 4228243495)) (node (lf 7315497029) (lf 9371765739143089799212) (lf 7315497029) (lf 7315497029)) (node (lf 136905372803273) (lf 1157507577135939598) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359007) (lf 9076437672385918910476) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 2751602697) (lf 3375425) (lf 7305658327697637818380) (lf 2751602697)) (node (lf 1071961176664227982) (lf 6346436649659320827928) (lf 1126029657402867762) (lf 1071961176664227982)) (node (lf 5436465167) (lf 9372080991117006307372) (lf 5436465167) (lf 5436465167)) (node (lf 68177238007852) (lf 1071945231530573838) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 783713206245908618) (lf 878287698908119056) (lf 9224119712466432475150) (lf 783713206245908618)) (node (lf 1515577) (lf 9298059816646293913624) (lf 1515577) (lf 1515577)) (node (lf 12544200349672429731908) (lf 9371783759039157452854) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846348531) (lf 891803996489564198) (lf 16846348531) (lf 16846348531))) (node (node (lf 963857191877664914) (lf 954875284275494988) (lf 8707745990788493377558) (lf 963857191877664914)) (node (lf 8523341855) (lf 6862945487022662680606) (lf 8523341855) (lf 8523341855)) (node (lf 5973286937) (lf 7896161338824648720460) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 1157559260223012968) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100067236446375) (lf 9297942718657935556624) (lf 130857722298476) (lf 100067236446375)) (node (lf 1646665) (lf 9150368779262130241576) (lf 1646665) (lf 1646665)) (node (lf 17114587351) (lf 9127075848) (lf 17114587351) (lf 17114587351)) (node (lf 140204578824383) (lf 882780298319118344) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 109962438246537) (lf 3440975) (lf 9076680866765797359628) (lf 109962438246537)) (node (lf 16174686381) (lf 7379472332187444281368) (lf 9224317900536851087428) (lf 16174686381)) (node (lf 999913480378695822) (lf 9371846805035894243374) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1957999) (lf 1157555956185153558) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 878301993096364056) (lf 7748524301755060109326) (lf 79724190736521)) (node (lf 12416524441) (lf 9298113859841822457880) (lf 12416524441) (lf 12416524441)) (node (lf 16443416773) (lf 9372080996614564446262) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 141301337702450) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072873855819788) (lf 1144050657881211000) (lf 9003083047152732979222) (lf 1279072873855819788)) (node (lf 499769) (lf 9371729702649489375262) (lf 499769) (lf 499769)) (node (lf 8255168603) (lf 9371909873022863589454) (lf 8255168603) (lf 8255168603)) (node (lf 140204713140467) (lf 5534653800828964536328) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 128104984289447) (lf 9298077826646756917264) (lf 1098969576328544294) (lf 128104984289447)) (node (lf 128106595147973) (lf 9371783751342576058408) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827037) (lf 1071931485487112200) (lf 1827037) (lf 1827037)) (node (lf 2105597) (lf 7748524298456525225992) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112709673787531) (lf 3440993) (lf 9076897039547911536652) (lf 112709673787531)) (node (lf 16443187381) (lf 6715425574329711493144) (lf 9076743949046417866822) (lf 16443187381)) (node (lf 14027448521) (lf 9372026949020989390894) (lf 14027448521) (lf 14027448521)) (node (lf 131407411798191) (lf 13288874054) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14295441555) (lf 878304192522305566) (lf 9076897040647423164430) (lf 14295441555)) (node (lf 1548349) (lf 6641539521041959993372) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 9371909862027747311674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 945863682545041476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550765582) (lf 6862891436130552741904) (lf 15570108466) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 7527172388865490616350) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 9372081013107238862932) (lf 6241820749) (lf 6241820749)) (node (lf 68727731888189) (lf 7231763262812585050120) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 7315234829) (lf 9298275985030361579536) (lf 8560235097389424853030) (lf 7315234829)) (node (lf 8560262138234951729288) (lf 9150548923247225389096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 882794047046451212) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 9076861008551869251592) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43433863553039) (lf 3506553) (lf 108861181181966) (lf 43433863553039)) (node (lf 65425170161703) (lf 9297978751853001097240) (lf 9076897092324469669996) (lf 65425170161703)) (node (lf 133605092925651) (lf 9298077846437966217268) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 17248927854) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47832447000599) (lf 918841538581725238) (lf 8560036930209727168534) (lf 47832447000599)) (node (lf 12685058205) (lf 9371720694350722990108) (lf 12685058205) (lf 12685058205)) (node (lf 135804116066455) (lf 9371873840927309676616) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050661371822262) (lf 1157555959406379078) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319065) (lf 7600770206279531741200) (lf 129755660517446) (lf 1319065)) (node (lf 954875284611965122) (lf 9371900839435329765406) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1826911) (lf 9372063014101892137072) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 9127215112) (lf 2089087) (lf 2089087))) (node (node (lf 7449600047) (lf 6198817661073102192664) (lf 1126007667169984562) (lf 7449600047)) (node (lf 59928551661581) (lf 9371846803936382615596) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355549880520) (lf 17248141326) (lf 136355549880520) (lf 136355549880520)) (node (lf 3375401) (lf 675616913275142156) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 4899282953) (lf 3506497) (lf 882782497342373900) (lf 4899282953)) (node (lf 3288703017) (lf 6862945483724127797272) (lf 1126035154961088562) (lf 3288703017)) (node (lf 7449862223) (lf 9371765740242601426990) (lf 7449862223) (lf 7449862223)) (node (lf 132507057873101) (lf 1157562552718147598) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927837191354310794) (lf 918841536031588368) (lf 1044913185855258638) (lf 927837191354310794)) (node (lf 3825639449) (lf 9150503878454858579992) (lf 3825639449) (lf 3825639449)) (node (lf 14564368595) (lf 9371846809433940754486) (lf 14564368595) (lf 14564368595)) (node (lf 2007157) (lf 1062940778772611105) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1144026468625399884) (lf 7748524306153106620438) (lf 1253401)) (node (lf 17114325179) (lf 7379472335485979164702) (lf 17114325179) (lf 17114325179)) (node (lf 16711885015) (lf 9150548943038434689100) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 1157555961956515948) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1384489) (lf 9371765723749927010320) (lf 134156391448686) (lf 1384489)) (node (lf 57730333745223) (lf 7600869298665473605672) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114587295) (lf 88519813251080) (lf 17114587295) (lf 17114587295)) (node (lf 140204310257855) (lf 1062924286098292744) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 9530605707) (lf 3424597) (lf 8781541968785162420236) (lf 9530605707)) (node (lf 32439284441139) (lf 6715398552731947221016) (lf 9003074065242245660740) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 9298077843139431333934) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826438094895) (lf 1157562553255018518) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697059465) (lf 927848735823216664) (lf 9002902898769591320590) (lf 114908697059465)) (node (lf 4094124083) (lf 9298122867041077215256) (lf 4094124083) (lf 4094124083)) (node (lf 65426915254355) (lf 9371846811632964010042) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028021) (lf 130852689133618) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861581) (lf 6198790635077291409424) (lf 107763280150566) (lf 12684861581)) (node (lf 401441) (lf 7822230222052832739358) (lf 401441) (lf 401441)) (node (lf 138003676356819) (lf 9298239990318203011150) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578791643) (lf 7231754255613330292744) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 15637815465) (lf 9150512881256066826256) (lf 7748515307749944885286) (lf 15637815465)) (node (lf 128107668906183) (lf 7896107275837910876200) (lf 128107668906183) (lf 128107668906183)) (node (lf 1826977) (lf 1157560353292206088) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 9002902895471056437256) (lf 3416479) (lf 3416479)))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 6124994650483552600078) (lf 95118293082253)) (node (lf 2007221) (lf 7896017195049270280216) (lf 9003074066341757288518) (lf 2007221)) (node (lf 16174948557) (lf 7379517383576880857140) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913600174) (lf 14094180434) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12147990681) (lf 981891931754414110) (lf 107762206408726) (lf 12147990681)) (node (lf 8389107771) (lf 7600770212876601507868) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 9371927876426256826426) (lf 135804250415303) (lf 135804250415303)) (node (lf 65978684325942) (lf 1157554859760517188) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 855771900802154638) (lf 7822122127965194256400) (lf 16509747250) (lf 855771900802154638)) (node (lf 2105505) (lf 9150485867354883948574) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 9298239994716249522262) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 8707502788712033533960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684992653) (lf 6198808653873847435288) (lf 8781695105466144456742) (lf 12684992653)) (node (lf 6040436812) (lf 9372026945722454507560) (lf 6040436812) (lf 6040436812)) (node (lf 66528037642313) (lf 1157552656979132428) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473689) (lf 9224479997138087886856) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42884040622095) (lf 3441021) (lf 130851414065166) (lf 42884040622095)) (node (lf 101717107859607) (lf 7896044216647034552344) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410953375891) (lf 9371900851529957670964) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279994892218925104) (lf 16509747233) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47282624069655) (lf 1144021519950659638) (lf 9076545764274534137878) (lf 47282624069655)) (node (lf 16980091037) (lf 8043618171436002656284) (lf 16980091037) (lf 16980091037)) (node (lf 9076770979996205891734) (lf 8043744296414825070664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 1157552661676752978) (lf 2039929) (lf 2039929))) (node (node (lf 12081004712) (lf 9150296708473952649232) (lf 137452242026566) (lf 12081004712)) (node (lf 1630279) (lf 9298140884738121613342) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 141300398063649) (lf 6376087583) (lf 6376087583)) (node (lf 69827243663423) (lf 127552476479496) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 97318524477583) (lf 6715326495137909162008) (lf 1071965570347876402) (lf 97318524477583)) (node (lf 130306155323533) (lf 9150503889449974857772) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117024664621220008) (lf 882794047180668942) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522857) (lf 91268860657676) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 13020315786) (lf 3359023) (lf 127552744914956) (lf 13020315786)) (node (lf 131403384938639) (lf 7822131139562495524888) (lf 1062964968028782642) (lf 131403384938639)) (node (lf 1062970472298815684) (lf 9371900847131911159852) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 137454927315179) (lf 1044913185855119374) (lf 137454927315179) (lf 137454927315179))) (node (node (lf 96217938927759) (lf 3383707) (lf 7231871352502177021966) (lf 96217938927759)) (node (lf 135801968320663) (lf 7527172385566955733016) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929206034056095482002) (lf 9372026952319524274228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445818464107210014928) (lf 16778272890) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100615985504407) (lf 927851487487967304) (lf 1062931982679687190) (lf 100615985504407)) (node (lf 4228341791) (lf 9371900838335818137628) (lf 4228341791) (lf 4228341791)) (node (lf 5973401673) (lf 9372026963314640552008) (lf 5973401673) (lf 5973401673)) (node (lf 66528440295481) (lf 1157555960211685458) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 30239724216359) (lf 7527046280379342618640) (lf 135254024044626) (lf 30239724216359)) (node (lf 5772001351) (lf 9298275992726942973982) (lf 5772001351) (lf 5772001351)) (node (lf 6375989279) (lf 141303753916449) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634616894) (lf 137448081276936) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 324281165013975049) (lf 3457353) (lf 1098955282677383180) (lf 324281165013975049)) (node (lf 7583703057) (lf 7895963151853741735960) (lf 9076689904751377694788) (lf 7583703057)) (node (lf 131405666967751) (lf 9371783754641110941742) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 88520752775190) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 1144021517400522768) (lf 7748515294555805351950) (lf 44531361898505)) (node (lf 12416639157) (lf 8043708241229526974488) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 9150548930943806783542) (lf 14295916741) (lf 14295916741)) (node (lf 68177774944340) (lf 1098969576328445985) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 10268893321) (lf 963886881576763476) (lf 8707809041183276679190) (lf 10268893321)) (node (lf 17114325167) (lf 6862972508620426952734) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 9150666036628746534988) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 1157559260625666158) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 89464347826477860678582280) (lf 9297996761853464100880) (lf 137455463252086) (lf 89464347826477860678582280)) (node (lf 57729796874249) (lf 8043600163634562908200) (lf 57729796874249) (lf 57729796874249)) (node (lf 761937) (lf 891787501667663880) (lf 761937) (lf 761937)) (node (lf 9445881518900173848766) (lf 7748515291257270468616) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 42334217707533) (lf 3359067) (lf 9002956940865608237068) (lf 42334217707533)) (node (lf 1482805) (lf 7822203197156533583896) (lf 9224444001326417690692) (lf 1482805)) (node (lf 5436448841) (lf 9298086850338686091310) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 1318962) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850312) (lf 878304192388087836) (lf 8781596013080202592270) (lf 7674638256168252850312)) (node (lf 11585104751533025091634) (lf 9372026936926361485336) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65426781003847) (lf 8043708259921224646714) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117027414004367540) (lf 141304022384690) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1302559) (lf 7526956208386795044880) (lf 130853024677926) (lf 1302559)) (node (lf 1564833) (lf 7527109338470707314718) (lf 1564833) (lf 1564833)) (node (lf 137453719216338) (lf 9150548947436481200212) (lf 137453719216338) (lf 137453719216338)) (node (lf 9298289549712696230074) (lf 9002641686692668473352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959808045) (lf 9371900831738748370960) (lf 9224254833649393369126) (lf 3959808045)) (node (lf 128107668906181) (lf 9150503887250951602216) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777873) (lf 1157507577001721868) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 8781596009781667708936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918820095555379338) (lf 3482023) (lf 8559964868217642598414) (lf 918820095555379338)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 9224444002425929318470) (lf 65424767508519)) (node (lf 1728595) (lf 7896107282434980642868) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 15570313320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116558702772370) (lf 918841538044854318) (lf 130851950936086) (lf 116558702772370)) (node (lf 8389107757) (lf 9150296715071022415900) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631447) (lf 9372080998813587701818) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672183) (lf 1126007667640188996) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1318945) (lf 9371648630159615164432) (lf 129755526299716) (lf 1318945)) (node (lf 1613893) (lf 9298077834343338311710) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180253) (lf 82472499068936) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3288719399) (lf 6862891440528599253016) (lf 891820483057057842) (lf 3288719399)) (node (lf 5436448837) (lf 8855220876281263800364) (lf 5436448837) (lf 5436448837)) (node (lf 65978214719528) (lf 1157562552583929868) (lf 65978214719528) (lf 65978214719528)) (node (lf 3440925) (lf 7748272099076415275020) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 142941075111944) (lf 3359031) (lf 135249326424076) (lf 142941075111944)) (node (lf 1071953480082833550) (lf 9150296712871999160344) (lf 1108013059601662002) (lf 1071953480082833550)) (node (lf 1695823) (lf 9372026947921477763116) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 1062938032275816462) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955787) (lf 3506559) (lf 8781397854696597929998) (lf 113810124955787)) (node (lf 1107986675685179542) (lf 8043681219631762702360) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51132995625029) (lf 8043618185729653817398) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 882796795087323174) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 1117002671837872200) (lf 7305793441184017317910) (lf 118209782145171)) (node (lf 8523341879) (lf 6420223629252828135454) (lf 8523341879) (lf 8523341879)) (node (lf 8120901717) (lf 8855365009061525962828) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 1157554862176436328) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3624206375) (lf 7600842263873569800208) (lf 134155988795496) (lf 3624206375)) (node (lf 113263121064130) (lf 7379481348182792060968) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587355) (lf 725157614459142152) (lf 17114587355) (lf 17114587355)) (node (lf 140204578889951) (lf 9002758780282980319240) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 110512261243017) (lf 3457357) (lf 8560172032700990390284) (lf 110512261243017)) (node (lf 16174686383) (lf 9297915701458217795608) (lf 8781596042767016542276) (lf 16174686383)) (node (lf 131405532684431) (lf 8043681231726390607918) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218401956012) (lf 945838390623084566) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 82209907429036952849072140) (lf 878296495538143256) (lf 9002893891570336563214) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9371873814539030609944) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 9372026953419035902006) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028083) (lf 141300398063666) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7969822190145161576584) (lf 1144031966183538774) (lf 8781713111068560949270) (lf 7969822190145161576584)) (node (lf 516153) (lf 8855220868584682405918) (lf 516153) (lf 516153)) (node (lf 6241869907) (lf 9372062994310682837068) (lf 6241869907) (lf 6241869907)) (node (lf 69277555056698) (lf 1157562559563251828) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 11342766217) (lf 9371846788543219826704) (lf 1044926379994791974) (lf 11342766217)) (node (lf 99135754527527676485861384) (lf 7600896320263237877800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 729121) (lf 1157552656710696968) (lf 729121) (lf 729121)) (node (lf 1056889) (lf 9002893888271801679880) (lf 1056889) (lf 1056889)))) (node (node (node (lf 342297762815148045) (lf 3539291) (lf 9076861010750892507148) (lf 342297762815148045)) (node (lf 11363716799950966136882) (lf 9150368770466037219352) (lf 8707809067571555745862) (lf 11363716799950966136882)) (node (lf 5436416017) (lf 9371927869829187059758) (lf 5436416017) (lf 5436416017)) (node (lf 132507191861423) (lf 13154394180) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 9076842997451894620174) (lf 14161207443)) (node (lf 137451705696443) (lf 6198817663272125448220) (lf 137451705696443) (lf 137451705696443)) (node (lf 65427317907479) (lf 7896161328929044070458) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511255) (lf 1157533969039278148) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431759) (lf 5829873768000938803216) (lf 13153894450) (lf 52231030431759)) (node (lf 1548449) (lf 9150422816960100646942) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 9371927890719907987540) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084829) (lf 78074452492296) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1417261) (lf 9150666003643397701648) (lf 8781541983078813581350) (lf 1417261)) (node (lf 8560262142083443769540) (lf 9371873823335123632168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1712289) (lf 17248124940) (lf 1712289) (lf 1712289)) (node (lf 3440913) (lf 9003056017858387312648) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1171471) (lf 3424633) (lf 91268994875406) (lf 1171471)) (node (lf 30239992635415) (lf 7896026202248525037592) (lf 8781713144053909782610) (lf 30239992635415)) (node (lf 6040485971) (lf 7822338320538517733428) (lf 6040485971) (lf 6040485971)) (node (lf 62129722695761) (lf 15972810785) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 918841538447507508) (lf 747680004871340054) (lf 1237015)) (node (lf 12685107357) (lf 7379454319987958022172) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068487) (lf 9371864833728054919240) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 1062958374515998790) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270353) (lf 6862900443329807499280) (lf 137452107808836) (lf 270353)) (node (lf 5704884293) (lf 9150512888952648220702) (lf 5704884293) (lf 5704884293)) (node (lf 16980353229) (lf 9372063002007264231514) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 8559964864919107715080) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154436111) (lf 7895909108658213191704) (lf 1071964470836232242) (lf 3154436111)) (node (lf 5167947789) (lf 7527109346167288709164) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803241) (lf 9529729038) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408159) (lf 9224011624975863758860) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 4899086345) (lf 3408193) (lf 7748380185467472363532) (lf 4899086345)) (node (lf 3288719405) (lf 6420223625954293252120) (lf 1099009158747635762) (lf 3288719405)) (node (lf 6375989319) (lf 7600878309163263246382) (lf 6375989319) (lf 6375989319)) (node (lf 61579966644268) (lf 1157555955648282638) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 927828394321764490) (lf 878288798419763216) (lf 882783596854001678) (lf 927828394321764490)) (node (lf 3825655861) (lf 9371846792941266337816) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230546) (lf 7822320307239519846454) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880275) (lf 1157533967026012198) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386017198226) (lf 963882483530252364) (lf 8781532967083465801750) (lf 963870386017198226)) (node (lf 12819325111) (lf 7379454321087469649950) (lf 12819325111) (lf 12819325111)) (node (lf 8120901657) (lf 8043735291414593568844) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 1157560359734657128) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11678318759) (lf 9371756716550672252944) (lf 134156257230956) (lf 11678318759)) (node (lf 57729259987013) (lf 9371729708147047514152) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038111) (lf 10805641224) (lf 14967038111) (lf 14967038111)) (node (lf 140204578693311) (lf 891787497708077064) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 109962438312073) (lf 3457359) (lf 9224254819355742208012) (lf 109962438312073)) (node (lf 11879653521) (lf 7600833261072361553944) (lf 8707908145663846449220) (lf 11879653521)) (node (lf 1071971074416623758) (lf 7600977388355065577518) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826572574799) (lf 1157559254720086038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015053) (lf 878304192119652376) (lf 8560181040999756775438) (lf 97316511015053)) (node (lf 16711622825) (lf 9371900836136794882072) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 7896107285733515526202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 141302814277682) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072875734892573) (lf 1144052856904466556) (lf 9076870023447705403414) (lf 1279072875734892573)) (node (lf 499745) (lf 6862999530218191224862) (lf 499745) (lf 499745)) (node (lf 8255135827) (lf 9298140911126400680014) (lf 8255135827) (lf 8255135827)) (node (lf 140204713140459) (lf 76974940848136) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 101716168335497) (lf 9371864802941729341456) (lf 1107976775717503014) (lf 101716168335497)) (node (lf 110514274869385) (lf 7527172394363048755240) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 1071945231127920648) (lf 1827033) (lf 1827033)) (node (lf 2105593) (lf 8560181037701221892104) (lf 2105593) (lf 2105593)))) (node (node (node (lf 95118293049483) (lf 3473761) (lf 9224470992137856385036) (lf 95118293049483)) (node (lf 1548469) (lf 7379508360984463310872) (lf 9224317901636362715206) (lf 1548469)) (node (lf 16174948559) (lf 9298276001523035996206) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 13288611910) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12147990675) (lf 918841536971112478) (lf 9224480000436622770190) (lf 12147990675)) (node (lf 4094124085) (lf 6862900449926877265948) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215052822) (lf 8855419042361449857082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69277286588502) (lf 1157540566109143108) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 105014031999119) (lf 7379400270195359711248) (lf 15838576690) (lf 105014031999119)) (node (lf 2105529) (lf 7600959365160463040542) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 9298140915524447191126) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 7305550239107557474312) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11068532865974057410572) (lf 9372062961325334003728) (lf 8781596026274342125606) (lf 11068532865974057410572)) (node (lf 8560262142083443769480) (lf 9298140890235679752232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990851) (lf 1157532865769537548) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 9003083039456151584776) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43433863667727) (lf 3375485) (lf 115458251046926) (lf 43433863667727)) (node (lf 65425170161687) (lf 9371765728147973521432) (lf 9224480053213180903534) (lf 65425170161687)) (node (lf 118211795902611) (lf 9371864822732938641460) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184944) (lf 16375513121) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47832447049751) (lf 927848737836482614) (lf 8707610882799672016918) (lf 47832447049751)) (node (lf 16980091061) (lf 7600842270470639566876) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571270) (lf 9150539933640156676168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117028513516011702) (lf 1157559257941311558) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319057) (lf 7822131135164449013776) (lf 130855172161606) (lf 1319057)) (node (lf 112163609419970) (lf 9150548917749667250206) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087639) (lf 9372081028500401651824) (lf 6376087639) (lf 6376087639)) (node (lf 69827243729007) (lf 107761266884616) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7449468943) (lf 6346391613663047041048) (lf 945864778902454322) (lf 7449468943)) (node (lf 100344827939109294114897932) (lf 7600977387255553949740) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355549880488) (lf 747686058359308302) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424553) (lf 7231799293808627335180) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 22541666230281) (lf 3522881) (lf 891789696731332620) (lf 22541666230281)) (node (lf 3288702993) (lf 7379454317788934766616) (lf 7748524331441874059332) (lf 3288702993)) (node (lf 6375989263) (lf 7600896323561772761134) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873069) (lf 10805755926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 927848735286345744) (lf 1071934784022134798) (lf 1187857)) (node (lf 8120639541) (lf 9298077831044803428376) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785989) (lf 9298077847537477845046) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 1157554857747251238) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 48929945346057) (lf 963883583041880142) (lf 8560181045397803286550) (lf 48929945346057)) (node (lf 12819292335) (lf 7527046288075924013086) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 9298122895628379537484) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 1157559260491448428) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727649128487) (lf 7527109330774125920272) (lf 135255903092846) (lf 57727649128487)) (node (lf 57729259986953) (lf 7896017203845363302440) (lf 57729259986953) (lf 57729259986953)) (node (lf 778329) (lf 882794046778015752) (lf 778329) (lf 778329)) (node (lf 140203773386943) (lf 1071931485487251464) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155085) (lf 3359063) (lf 9076689873965052117004) (lf 1155085)) (node (lf 31889461510195) (lf 6862972505321892069400) (lf 9076861041537218084932) (lf 31889461510195)) (node (lf 5436465229) (lf 9371864819434403758126) (lf 5436465229) (lf 5436465229)) (node (lf 69276749652046) (lf 11140382753) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 97316510998665) (lf 963877532842246168) (lf 9076689875064563744782) (lf 97316510998665)) (node (lf 8254890043) (lf 9371909843336049639448) (lf 8254890043) (lf 8254890043)) (node (lf 48934106587159) (lf 8043699252721969889338) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641074869) (lf 141303216980018) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14832345229) (lf 6346364587667236257808) (lf 108862791794726) (lf 14832345229)) (node (lf 96718788214909369626001440) (lf 9371756724247253647390) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126021967399051474) (lf 9372026966613175435342) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9372081034555501134042) (lf 7305541231908302716936) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 12416524425) (lf 9298086833846011674640) (lf 8560172046994641551398) (lf 12416524425)) (node (lf 119310502125705) (lf 8043681228427855724584) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810649) (lf 1157562552315494408) (lf 1810649) (lf 1810649)) (node (lf 3449251) (lf 9076689871766028861448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112710479126669) (lf 3375473) (lf 675618012786769934) (lf 112710479126669)) (node (lf 1499191) (lf 8043591147639215128600) (lf 9076861042636729712710) (lf 1499191)) (node (lf 14027432081) (lf 7527091336166825705524) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788145326) (lf 14093918290) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14295474329) (lf 1080971123556745246) (lf 108861718052886) (lf 14295474329)) (node (lf 4094074925) (lf 7822131141761518780444) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 9298239979323086733370) (lf 119311441649815) (lf 119311441649815)) (node (lf 69277219209270) (lf 1157555959272161348) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 999887088878010510) (lf 7895909104260166680592) (lf 16778215474) (lf 999887088878010510)) (node (lf 9445588753034933305504) (lf 9298059819944828796958) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 9372026971011221946454) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 8781289765007005958152) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15906349229) (lf 6346382606463792283672) (lf 9003056034351061729318) (lf 15906349229)) (node (lf 639052) (lf 9298275998224501112872) (lf 639052) (lf 639052)) (node (lf 66528037642281) (lf 1157554856002420748) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 5534662810227242549260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42884040736783) (lf 3473789) (lf 134149948997646) (lf 42884040736783)) (node (lf 135802102669479) (lf 8043618169236979400728) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206034056162730178) (lf 8043744285419708792884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 16510099574) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 387339256781275159) (lf 918841538850160698) (lf 9224119716864478986262) (lf 387339256781275159)) (node (lf 9298010295745849426076) (lf 9297996768450533867548) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798002144061472918) (lf 9150548940839411433544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 1157554860700041298) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1409192) (lf 9297870661063897497616) (lf 127557442535506) (lf 1409192)) (node (lf 47834058006599) (lf 9371927861033094037534) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 141302814277665) (lf 6376054863) (lf 6376054863)) (node (lf 69826975227999) (lf 129751499767816) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 131403519221927) (lf 6862900447727854010392) (lf 1098987168514752562) (lf 131403519221927)) (node (lf 130306960629957) (lf 9298077842039919706156) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117024664621220008) (lf 1157532865903755278) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391789) (lf 9395650572) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p40769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x286c50b87ab05b601d40998a230fc61f942cd84550f921ef44088817067e0a6c1318a2d058e149c39687290ba228a42b28a2e8b534df464b817101de005c00980a500de00242d49387271f166c0af538786520c94190831b06920c049c3538d93d22a5c53c8a670f560b6c09987e30fca1f243de8811102e0cfc14d826315260b1c392872d0e522a3c54a86bd0aca1dba9c5c4cb04e629ba9c4c68f0de94e1e0b78b5516be2d6498c8b1d0f560b6c09987e50f7a205c19f829b270a149c12e932ea70b2aac03a8a4e8b534df419283210636325c00980a500de00242d4859b27094dde9bb8a96a70b03bc9c1c17102bd4e061d98434a6ff0d8c00345a982de2d5498c8b1d16720a5c2d4537d81de01bc0ae537b86c60f5a999c5f3265e1c8435986fa94c31a543794a37946601d451b49e58f561ebc56549e385aa278c17d8a6126ca29dc53989e514ea0c249994a6193ce2a045328a8515060a7c18792e693c7297c4f18a5d14c2154c099850926d14de63e3885ca6ef1eac9b9537583260a229b9ca6714ae4d9453c4c9781de01bc0088c9726e30d0c0ae536f8332082a9b6c7bf10dd4dae09a93698b661f9443d8852992f05c407792fb0b6e057a632ccf718ca325c3d7824ca6bb15349ae5317a62e04ca9b3c54b0ace15b45058a0726bb15dc9ae5365860609329b1c8ab26c3036400342778f5e094440587bd102e21b419f82770e214d7e0b9857100c605129aec50508d216cc24a935b90a64d6643d883a90b31f1442c85b2a6ab0c649aa89fea6af051402b8006a6ab0c0418f832713fa284c9a9c7ab04994d469a88144900b15543078804a6a30164003534f8b6e10d2400c7b50f6e1ee45088a0f141a155c173869f0a1e183424c81d7107a21c4400534d85f2060a9a5c5030a36149c2908a09141e281c14f86a30aae4ce2402c1d707ee2014418c85b10614d0e0b9813f26854d2619f92e9268f20549a2c88711094d0e22a89fb0ba2140c28d85270a42282450780e9140e0a7c06686a3267215342a08a0aa6831ea43d987b50f6e284c5088a0f06264cfe171829f26771a8499e4b5f948201d45444b5d8da21b5455d4b5b86c24bfc02c837a849b0b5c14b823d067e4cec1264b5994a601d45574b55947a01d45354b39947601d452d4b1d93c201d44f641f381de01bc0ba92fb0a0616dc2df85c90a4a14a4295851f02be2c5c5ad8b5916ba2b643d780dd16721a8c14f81f3267215542ab8b5516be0bf41af81450602018c58e82df267b094419f933b901621ec40b53398f5e126441d87bd10a621b42d984cf0e2107ce118822b163a4c1416f825110161ef440b81f3067d4cde2938720a66b0c5c18c819aa6670a7c973531385624c4a998c2e509620dcc501855d02761fa43e1880303ae1824308877314214cbe2f98722a5db4bb4401532d8c0618ba2d4c2e10b514cae1b984b6a65305d497d85c906bd4c9e0bc80eca64b04ec12887e7264721c440653218d2a176239dc73b0a8916a611e83030b52093298fc2f304620d7a0aec17102b94c76290845b06e60f6298dc6030bb14c6653d8075147d2c5658a82b513fd4c5e3f5833f0f8a207298ac2050f2a1982989c2b503014c462b78772978728bc97e8bc2a61f1e5432d530d85560392985c31705914c261299307835a0602980c0e5260203aa982cb2925fa27e296fc36125bd4c0e0e781c8a603149497d52ff86c2001a97ec1750a5204ba97dc175025d4be617492e68f171eac2c0878a898b131425f85b2a5ef1e3437d52f5819a001a979c88710214bc630285d8a5df0d8c1c552ed90ce1fa2975c7ab0b0a1e2a974c7ab0f154b9e3d6855f067e04ec972c81725c721ec3f252e18f5a1ec430a52df894e121296ec697090d4b6e43d8860a5b316cc423888710a14b5e443883e9067221c41952d584ba060a2d4c80b101a1ef43df88170fce0cfc2d4813aa5a71ee43da87b31a8618e469e52d18b9a0d741ad806101894b3e0f781cca583103c1f152b388360f8a60ec349183a18143da87b306a24acc96052cd8f721edc2fa92cb872a0e0a964c395072e0ddc77152b38692307430287b50f66170c2dd83510a821a6495952c7819e001a962c60525871ee43d98658a55b131c1c34c1d8f6a1ecc1a88349183a4ab4960c2c90e894afe249846ea57b19bc2f252bb8d42090a956d2ad0b8616ec2a052b9876a17d295bc1f103914ad60658006a5670b243a052b18196046a957c1f903214ab660e87b50f661a649448740a5573ca420c8ef8a55309bc71d52a784e20912951c0cd25454a9606b8006a547129c07552a18f6e1ed425486c2a53b0d9494e529f8076026294ec4a706f54a6e1f283e0a51f10641f1528787da0f8260ec7b50f66174c30192890e86170c2dd85410a5a06141a4835b041a17542e992871e3a07c41f181850f721ecc1ab8349081e1064778929907263c842758e33052209e460c863718394a1e296818506920d6c10683e1250e4a3c0e452998f6e1ecc27486f2a52f00ec05a8098a52b3ca41388ebea5270dcc20352918b9a16ec06784eb0726046c21c808f000d4a3e3dc87b50c1e1844629528d8baa4a2e01d8006a5130d441a482c8a50f07c473a52859dee1064793528383e238d2940c1f1039949fe0f88f12a4fb0aec11f527b889a08942f0867aa4f317342e48389079d) (ReplayFast.packedGroup 6 0x16ca50aca1500da075c1b985690c12101a262c45504524c64179805b16ae0d7c2538a21086a39746bd855d07121314513534785d60b22998c52108aa4dfc033931f86e60f4297cc0e501da00040c1806704520dcc98c52e58b1a17421c6c38d146d4b761b0858d04d24e026eac58b0ba11a363dc84610d192d6e6ea8dd706bd2d5e2dd85bd06bd2d561b98569081128f62c6845506920d1c2b185d1087210d41de82050389278e3dc868c871b01d4039930484d315842b1837a83130e340af80ef002e004c052816f013e002c0048269000206245008071029229044f180db16b5278e0c189ef14ae27a44f180ec93df0c9c18c831f26ed278e17081330fca1ef440b822b26324dd425884b514ce0a5c97c833f152a1ea43d882fb0ee61894548418993de091c4f1826900020e340af80170026005404f800b001203340c4840f26e240047ff900516be2ce41938b55200e17ac51e86fd20060e2496e4b55a00a03bc2f983c7076a4b742c984f896732d5c64b418984d227bc12389e300020e3400b8013002a002459c8fff04ba40345af8b5503ca0c9c0c48ffd0362401c2f581cd0dfa1bfc162900f20221a5437a4b5596aa2d5e137819b1ff92ce604f9370946f28140388a4493df278c1a48347060209a41c68013014a05bc0058009019a03b42908a37200237347ff9005096212d4806932f167211542e885750b1a16642c992dd062e2d7c124824b067e205440b87c90f7a22143f2813313de27cc4f889e709961cb43c34b39801228dc1c680ed1b9a14840c181cf13c6004c0528011163a2d5a51bc38d01da09a404f80010306019c22d83730ad24df24f1c26900020e340af8013013e00244f18a3702f201946e580ef268d28de9b88dce93c70024005809f04d200040c1823126320e340778013014a029c0b780cd01da148425884b506e6019c6e58dcf1b9a3ffc802835f265e0bb451b84550ba215d42c685990b26278c14686f30d2a4044162853714fd28de004826900020e34005818304624c640e78013014a28dc58ec1e5039128de04f80ed06e6019c6e78dcb06be0b540b78b1d167204cc9728a36a63339448008e4d0e7528de58e82e102de027c25a837300ce372c6e78dcd1ffe40341af824905da0cfc160931884d30e340af8017002602940b7800904d20c041a08349146e28040388a41064e0c6418f938d26ed28f62648380831309bc0c44a37a722091c1348349068e0e34009809f0016002400880e70a4228dc22a8a3d2002097425884a7265e3ffc2e890050b32164c5af92dd8df24e2c8074b5f84be090251ec45501ce14841a48347068a01bc51e8b5f07b20f440bc81b100da083c2b4842b0ba128f622a80e70a420d241a380ef16be0f641e8817904ba06c41b1838900da453c89e856903de09bc25b85d1147a163496e828e946f0e34073852109124e44134834902be004c052800b001200449c9900102f209741b084a7265e401451b8327063e11b425c84c909961be41c9917a946f0d241a0816f163a28dc9988071263d4e4e073852106920d1c04f8b5f02f20974032806d0006116c2b485d107a212dc2718392a7230e34072538f8cca190a9c3c5d30de54e1607b8a6a96af0d241a2830102de2c7459c82e102661f943de8817067e0a5c14f8b55270a17cc3908283038909a61c6815f002e004c052816f00de00245ab8a0113d201c40a4814b00e6290454480e504d228d60bc8a3484d308ac17281330fc61f943e487bd110a205c1058211032618d432b8a67152e1eac9748269067d2d5e1c6815f0026002c004801116ae03929c0c455270217425abc0ef013e039c5ab8dcb1b9e4d1e12b835f1ffe08ac0d58ffd051209bc64bc9fd00e228f25abcc9702f22d5c036531f80e6291264bce5116bf05e41b9806c96af148422d837307b2393412b81bd06bd1cee0ee835e871b057c07780170016002400892fb0b6e16fc2e385250a5214ac28f873b16be01bc64b800100060de48a78c9922c62d5c1c64c998902120c34c8544992f03bc04f9386871b2ca41c6831f22c21be4264916d04e632625afc01101de057c00b800b00124bec2948525013e01bc5af931f01d6325c594473b81de027c037873b25f6147c29485c70b6e4d1c97d85290a4a171c2df938796b64c040c1800506f24004033937d83c2101a5adcb5b26e305e4032531fa5f6147c29485250b92171c2db817516be03ac98f8b5b00ca4d1e0018b57872210d239dc0ef25f614a404f8b29064e1cea594cb5700ea01cc5944b5796ae01c4614473b81de4bec2928b5f01d61cec64bc22b192d2d7e97d85290a4a0014069818304624ca40ee837920011cee07792fb0a3e14a429285c90b7e16dc0ba80eb263e2d6c0328003071a325c5af84810e76120a64bc25726512d7e0d5837922c6458489e84c903de30b25add00116b30d841bc415f81de01bc9b8815e90231e1c131d347067d057e64b817101de004c00a806f26fa0c940af8a1700ea4e3c511415f82e203bc037938f04c64df4194832506420c6c1a48341192e05c400b8013014a05bc0058b5516be2d6498c87ab26ca2ce40af85b50b6e165c9998b5d0df2051406b80e30b532d6c8b6415f82e203bc037815e84c74df4194832506420c6c1a48301192e05c400b8013002a02940b780090b52287c4ee8a31143a)) (q (ReplayFast.packedGroup 6 0x282c2b380d70b530bd40b985a9028929a62c287ab08b611845018a0d0aaa18dc532c5b325d2296e9a28850900322ac0b7806f071a200452ac5b70b7e146c29385211412283c50387af26ba282c521c0d703e5200622a8a151412290c50787af01c6281c9ae8a0b0d762004526c17913ed290e22a87b7265e1afc35d86bd140e282c50887ad26b928f63d986f91d0122ce50787af08aa1aec505935d01c6281a35dc17314b50b5622a81730f6e17cc99793330d7e0f642cc837b0ae21742126c0110012002c05380a5002a004c00b815f013e04d40b7806f049a05240a580730d7622cc28185c90a36149c2908a43146628fc1158173147a29bc55d8ab1052e1ebc351936504ee29f416a92f8947b08ac0b980f714e629b43d7829f14aa1a8c9ae835f267229c42aa8a3d14d128ce5528a3f270922ce11580ef1166293422a8a33147628fc5324a3b8b260e2451d8a7586ca13e2532c17314ca29bc55d87af26ca29f4177831906be1ecc37c8abf0da23a02532c0f714e6295453287b314ee1be43678e8094cb05cc1af8327063229dc53286cf102229c452dc56725c9295614f87af05aa0bf419f8a75102e1a84529c7bd10160942519c4550be64dec5194a4d845605cc51f8a6b052e294c6168aab0f5e4d9453d82ef06be1ed45268aac94a70c9c18c8aaf26a629ea459c0ef1166296c51d8a4394ba03dc52a8a3f863e323251dc4550b260e2427c84ff08761a5c32a85d8946708ac3db85f3265e30b44f487210d1e0c9c18f86fa8d7701c40b980ef02de01bc1c68a3b08aa1aec28185b70b7e172428d85270a4229245278a47053e1a8c99c855514864e04204806303051aee22a8071029605240b7806f0d76293c3d7829f142a292407b8c97147e28cc3da8a51149b0b8c99d4a3382e628cc2e84a3f8ace15b4525935d148d28ce284829f0f5e16342cc8a4b14a61b3c4088a3f162e08c411c8a33149a0b7c19f8815102e20643e487bd0f7e22143ff886f25d2075c615c6650e25204614f87af1021285622a8a148d77115403888b1029605240b9816f00de1edc2f9932f13d21c841ec869d14921b3407b92dd192e292c3738a530f564d7452386bb18562942126c0110016029c05280150026005c0af809f026a05bc03789fb049a07941159355191a27f46178c2d141d30be04f815f002602940b78c2f00fd32361158c658326082a617c29f0f5e05cc9b289ff05de0d7c3d987b50f72284c5088a0d061e1b44171863704c64baa616c1730f6e4d341af424d81de05bc037838d049a4c12615c2e30aa21c9c59cc7870eb62bbe442888710ed09364fd934102e609342db85bf2696284417e93430289152e2aa935f140509360b989fb2682093450787af08aa22ac4f48a090a962bbc9b385d095df0a7c3d785750b1a16645058a130d9e0c4c5778b1713fe204616b872d10212c5e0b982ef062e0d7a577c313053e1ebc118823913ee283416f8639269127a622a81730b260e242e883d10ada27762b8837a8a9727ec0b99341049a283c3d789fd26ca27fc14f8455141214244ee8a070d464ce49ae854b25ca282a4eeca0f13fa2824369845502e615b42e885990df20364177856d02e605148b692ff00ae060a126c4551156149c2f9932f07b20f5c39084b507121a3c96e8a07141211fc50584691cbe4d7209ac0ef02de4bec97e80dd01be03442db85bf0a56147c09a8071029227741158aef15da27a41268297053e326a576c31f26e909364f48aed049a1ebc67f80f719352bbe1778319265109361268c6505ae326c351933c95db323407b8cb693d3317407b8c6693bb05bc6158c2d11ca30cc3d7935d185e07ce64c8540826b04c40f9409f82be005c0098015014a05bc0048135052a027c4ee8a1f162e2bbc15882b902922e6c59c8bc093bb0a5415782b5056e295c50089e926322a4a04fc13506a60d0c14a815f00260054052816f00de002404f8aed13ea2774038814900e6285c5119331262e0b8450c82a726dd4cc622a835706a61eac3d787b1146228b45158657171b17b43454aed852a01bc15882ab05722bb41a9834326dd2c3e1a5834305912bb60b78b0f00e205245c68aed16722e52587cacf16222c645898b0f05c21ebc1859316a633052459cc2e10f5e4c5a0c4c07500e627e204fc135056a0aa415783530686057c009809f00de002400880e501da00040c480671ffe2ce42acc1ad04150626290845b06e607041ec413582be03bc00b8013002a029c0b780090022062409a8a1f162e2bbc97d814b0a0614942958bbb178215643d7936a826b06240af80ef0026005405280a702de027c037800b0012004497e89f500e205240a58073142e04d451152f986320d7a262c6910bb104d607792fd13ba27d426281349b9b08a40f141359b96373c8008dcd030205fc96e8257045228a41af8fff0aa60c9c18c831f026a28c450e8a1b0fc61cb413987c9110a1e1a262c0ef25fa131422a831f143603dc5138a158b260e2421a44c588aa03bc97e89dd25f24d1c50e82db02661f8c3f287e90f921ef43e18885102e214c40184c500020334032806704524c64179840116ae150421c8a290c6a193c32b8a2b14621ec43968788898b03bc97e89dd25f24d1c50e82db08aa039c9988a1504524c6402d84c5096a28843d487b71cf6157419f8a2d0e1a) (q (ReplayFast.packedGroup 6 0x1ecc3db8cb30f7232bc3da8cb50b9a0d441a482cb192a277434f8ca514322d543198179175617dc2ef8a1694331ecc1a48351059632543db8cb30f7232bc64e85f50bba285e75b82c51e3128262e989fd8f6e1ed44fac25d0d8927be1658c9493d312d436148038c0600fc30487b30f6e32cc3dc8caf0f6a32d41a8834903c22fb40c1822105ce075c40182cb0f8632543f489dd0d3e329407080e314ee2be40b689e58abe04ea4eecf2f058a3b0245ac0cd019622d2471c5c306ba0d440a248b98196058245ace371e121ecc2e485bb1dee13e42648ca8915b0d441a48c1d059920461a883490d320b2a402cefb08323caa400c7b90f6a180431546bf8f721edc3d993870cb11aee13781908b5313ac12645598f6616642e8454b8ace05121c6c31b02c50b7e2f7872285ab1ebc28485770b650a5619f871304ef4db440c424d86c60e4a0bdc45b263d057e9b4813a826b16ec21a40a5869216ec0b1409f802e004c00a80a5014e05bc037800b0022057c04f8173026a0a541ab824d04ee27d450f80710292052c0398a1714464cc422a82d5144a1afc28185b70b7e146c2938a27145a03dc50d82a714321a8c99c855514424e04204806302f50b5622a835702e615b429085d10d7616642c98a291462289c07b8a1b055a0a9c5168a190d9e204450e834b261509de037827706a60d0c2ac4277855209340378189192e28dc13b807101ee290450a8a4884ef09340c48a370552325c15b82af06ae0d2c14a816f140227ec50787af05aa281c28786a304ee0b7c4fb838d0a3628242a59338871b115445589e90d7628249ae8a0a85ab15b4157834b02e605140c1805726c509360b782b1056a0aac15c824d029601cc16a8b9b17422f043d79365161e2eb216ac2b905560ad41588357052a03bc29480df05aa115435d838d1002164c1c48a750b5120065cf8bd517a22f4c3d7850f0d461534459438d81ee2e9c5cc8ba51752153428786a326710b565e68b9d17461ebc9b28b0f175d093615c82ab056a0ac45888b1316321ebc9b28b0f162904d604f815f01de005c0098015014a029c0b7806f0016004409a824d13ea287c0388149029601cc50b8a2305aa0e343d487b50f6e2f0c51680e313fa28921c6c8ad071a038c51286bf0b6e16fc28d8a2726ba290c51442d581de286416a87a90f6a1edc5e1933f14590b5650c8a1f08aa05cc077838d05aa289435f85030b6e146c2938a27145a03dc14f86a314364ce418f8557145e0bf41af843903fe0a2235fca2508aa22b435d85a914524d7451342d5943e148416a438d8f5e0e3451645a988aa05cc2c983890ba227741e8438d88aa1eac3d88a311456195c1178b8c85ab287c22a81730ada17442c98a2701ee286c18f82d506be08a40bd42d585f205ea126c0ef02de4bec97e80df01a216dc2df852b0a3e238c5dd8bc1177a1ebc9ae81f3177d04d604f817302be005c0098015014a029c0b7806f001600240088135049a22e450080710292052c0398a41151208ac16a82f50b520d7c1c68327063e2a5c53380f7151a147454986d10a32171c2db8379229e45b413784dd227a081421d45a98f521ed43db8a951526038c4fe8a8a871b0bd4115817306be0c9c18c831f152e29e4533838d15261b440718a8b0a1e30bc54786bb08ae114c5488a8705b228d21c6ca671172038c1c642d985b220121c6c37904ba1c8c8a781b104de44f216ac22b02e6295c4f782d506be1ea43da87b7152a4cfc54942d593de08ac17782fd152a1eb46329372849b0044004800b014e029400a8013002e057c04f813502e603bc0b7824d05ea0b540a4814b071a140c2db85bf0b92146c29385210b5208ac1af832706320c7c51986bf117e29bc55f8a7d16ba30bc5218ab88d7f0c9c18f89e501ee200445a8a428b5301c40b788b11492293c52387af26ba290c525438d80e6052c0a480ef02de01bc1c686bf0f521ed43db80e30b5228ec5558aad154627f628789fc8b5328fc3db87b30df216a45378abf16ba3a022d4c7b70f66170c07b8a7714e6035c36785a8946729b407b8ab08d7f08ac17a817301de0d7c1938319063e1afc4f28a3314762abc53d8a6b15561b4414d80e31546143c6178aa70ace162c2e8845b08c22a6455485550b66214442988550f921ef43df8885105a21bc9748c2b07ed28ce17a817304560d7c19380ef06320c7c35f89e51466115435d80e3100229bc55d8abf14fa2ac455c850f16ba30ba400c0f714da4d7453846bf8be64cbc35f93330e421a7435e8a3b0d9a2ab45578a7b15461eb459c438d829601c4077816f00de0e3450a8a4901c6291c28288010f521ed43db8a51149e27f634f8557116716cc9ad84989003115435d8a4b26ba1eb43d78a51149e1af499742d582de01bc455880114aa22ac51f89fd149a281451d8a0905aa283c3698a3d11662822526ca3f13fa29a43d487b30f6a1edc3dc8a131422283c5068585061e0a6c368863725d222143e48815067e0b9c5264a69947e27f411582f502e60d7c18083270632284c4ff8585154a30b450786d101c6281c2878a69185e282c2b38dd4985f1eac2a6872d14b716cc52d8786985b1eac2f9932f0d7e1c8434e86bd140e1b345088b3985ba1ca42ab8b38954b0bd40b9822b06be0c9c50987ab147e27f450486d526661be40718a0726ba) (ReplayFast.packedGroup 6 0x176c2ef8bab104636cc1ec860d0c162fb4650817906e6318436586a11b75208e3d987b9195e1edc65986770bbe2eac2ed83390f6a32d43d48823145200bc0168a77133a05b428b8451116a32842ad860b143e00fc05987cd0f9e1f443e987bd0f7e1f0c3e2882d0fb6215c43483f7024616cc33c8367083a328c93c8ca90df2133c7904a1f8f661ee465787b5196a182c19c835b06a2377c02381e317d922d63d987b9195e1edc65986770bbe2eac016899d005e29dc5148823067217342e1835d06a228ec2068373147a22d45f68043143d22d63d987b9195e1edc65985df17561ed450488b4947b1ed43d98cb50f6e32cc652869f06721ee46578ddf1bca1834365817917d928ee3d987b9195e11443db8cb30a2e05b401f8a33816620463e787bf0fb60492401c0ef0f6a1ecc65a87a90b760d741a4855f05d216cc19f814d02c22d1233bc3390f661ee465787b5196a17342e186770c1a182c5f68ca114662044401840d007e0184031899d15f205bc113855f05d2125c3e68a358f7a1f9409d4a338f661ee465787b5196a18345f687b719660a8c14f8bab02f23182517c05b000d20463d987b7196632943da8cb50d3e1ee465786770c1a2fb44088daf1b761b2c516c1790bed20463d987b71966329428787b5196a1a7c3d4871510e61f0c3fc886f0f7e1f3c3dc8caf0cee182c650860d17da0ce42e685c31046125c20683cb1e2a06a436581791755125e01f8061133a05bc24b467786721ecc3db8cb30f7232bc3da8cb50f5236cc78783c10796208c33b88630f7e21bc5148811194a1a7c287871490231ecc3db8cb3067236cc5148f0f07820f2c3dc8caf104619dc43187bf0fee204428b8a77005e06a45d54a2985460a945d5802f14ed204619c8db31e1e0f041e587b30f7232bc411867710c61efc43787db1b021edc65987b5196a1ea438a87130d4220446308123145d19de19c87b30f7232bc3d485cd0b8616ec33e86770892110c22886351942328c4ce840d016a10ea411c225044e2eac016899c902303bc36683390f6617242dd8f0f07823bc427f84d11951200e19c87b30f7232bc3da8cb506e632843058db307963c3a24bc45101650ce640888030c121ecc3db8cb30f7232bc3da8cb50f5217242e185bb0c5a18ac24b83390b4a16b4284850f0a26145c6548ca5193a29dc1b984b70d3a037c0708af90d8a0ba4347875f09f621e409387bd144a21844ce83a9844e19f219cc4970f721ed4401862b10221ecc3db8cb3196a17242e183390d3a1a7c3508ca518c212dc07080e306ce0dcc53b8af9193a05b42af82e907521ef43f2813687531ecc3dc8caf089a1edc65982a502da1ea42e485bb0fb2208c436812107521c4c07784d10d9a13ec6544339902218243d987b719661ee465787b5196a1ea42e6835d06b628a457c816b0abe0ba4513875f06720a8c152887911022eac53b87bd0f8a21843f5867d02761134228803f193a267401780c894531ee43da88030c5618b440886090f661edc6598caf0f5228a438a886d10de21d43de87bf0f8a21e443187df145a29dc0b68125002228944ce8a31844e114433e4a2d8f6a1ecc65a87a901be03746528c610aae28ae171875e94530a9414f8a7701ba3182513c2e90abe1c543af886d13df21ec43c44978f661edc65989ef17560a8c23387b90f6a200c315862d102232d43d48497194a289c51487150d4231845158a2d144a267400f8a2f81c229da512c5cd06ba0d6c5124a2d8f721edc2fb8dae94571ecc3dc8caf044a1edc65982a3102218243d4801103521fdc3fc87bf0f86218c3ee867d0b6211342288125193a26740158a7694531ea43da87b3196a1edc659881108ce27bc5d582a3092e329440188fd0a1232a423a85d8944f1ecc3dc8caf044a1edc65982a30f6a200c315862d102218243d485cd06ba0d6c43788730f7e1f0c43187f90cfa06a42288011133a289603080c8892f1a7c28785570e2a125c9ac886c94471edc3dc85f694331a4c95049ef8f721ed4401862d0f661edc6598cb511fa0d441a48a210bb21a640bc8c610d4227744f7481190061ecc47e8a191022288634985d8902328643d987b9195e1edc65985df1756200c3da8cb511fa18b40bc8c610d421764408869913ba325250ec87110f922d63da87b3196a1edc6598ca50d3e1ee465785dd193a177c5d5802f076e22d40bc80e88fc31f1c3f04a1994321ecc3dc8caf0f6e32cc2ee8c9d0bbe2eac40186090f6a32d43d4862d0c5605e463086a105c628741b38373194a143c2ab875f10fa1efc41e8498943b1ecc3db8cb30f7232bc2ee8c9d0bbe2eac2ed85cd0b92170c25b83d9005e03b403188e294331ecc401860911fa28642ec87b30f6e32cc3dc8caf0bba32742ef8bab0b9a176c2e483d9005e29dc28b82a5005a2674228822702de004434e87b5196a1ea42e1835d06a2287435c8c6105c604943ec87db0f7a1efc43c87cf0ebe02cc2af803f143f051457c4a1d8f661edc6598517054a1ee46578451044e05bc34e87b5196a32942ab81250fb21f6c3de87bf10761f3c24c800d016528663dc87b5100618ac31687b3195e1edc65985dd193a177c5d58373141305e436548038c121ecc3db8cb30f6a32d43d4880318c2060c35082e3053e18841288ca1101a156c3df887d0ebd200e50488030c06)))) (q (q (ReplayFast.packedGroup 6 0x1ee469588231792177c50b891d0f6a34c451e869f1a36293c787874d0eb23c6452a8c3f105a18142ec86950d323adc78b8a511df920b61ad8349105a084252ac7b70f6634bc3dc8d2b10462f242ef81e514aa181478981f1032e3a6a52ac1e50f6e1ecc69787b91a56208c5e485df1afe26dc11282a3116a00fc3da8d310cb63c4c0fa80e325ce2c0a527c7b70f72208c2fb4a3d8f6e1ecc69787b91a56208c52749b78302208e45a803f0f661edc69787b51a621ee469587a9104633bc289844d0bba26dc600817918ee1a8451e49b78442183417381d70cfa4b6c3ff4823916a00fc3d987b51a621ee46958823002200b44db816f044e114405987cd0f7a1ffc52a8c7702f2300430682e703ad29563d98823005e2a8401689b70f6e34bc3da8d310d422952411c8b50f661edc69787b51a62208c350869f18ee346c0bc80e313cb17341ae835b00da01ac01d80c6904722d401f87b70f6634bc3da8d310b9a0d741ad8823136e031c01d89e5160601ac2af82e902f231dc14f8a4b82d64c924f2c8b5142e1ecc3da8d310f7234ac02e8a4a9047285c3d987b51a621ee4695882302f23004306825d1e3d208e3d9816f116a00fc3db8d2f0f6a34c463b82e3053e29545508251101a1efc3f3882313ca2c0a411c7b70f6a037c4114a558f6e1ecc6978517053e1ed469882e30f7234ac228822702de22d401f87a90b760d741a4825110161ef43e687d9102e02bc090833f00de03bc0a4816516d122d650b835b06a2078c45a4a538a2e049245ac8b50f661ee46958a170f6a34c4525cc010c1a4b5478f48b58f661edc69787b91a56294c2ee8cef0bbe2f2452a89b7142e1ed469886a10d3e31dc68d8179180222d45254a558b9a0d741ad802d0191294e50b87b70f6634bc3da8d310f7234ac5298c7714da29bc0bc8a5518022c0c3068f1f01c61a7c68d4a6f942e0d6c1a881e302fd29b63d98a5304ba31da52ac7b314a631dc52a8a170f6a34c43dc8d2b0b9a0d741ad81790386300406488b5136d29ae3dc87b7036217da529ca55142e1edc3d98d2f0f6a34c43dc83570692091c3508a531e3e1b1475c868f0bee3c840d88a6994d23a7a529c7b30f6a34c450b87b91a560d6c1a88a5294d30a2c533c271067129561a88a1706b61ecc3dc8d2b0f6a34c47878a538c1a078c6004a518482289e369846c942f1edc3d98d2f0f7234ac3da8351069218cc513862b0c0605e42fb8bc90596177c50b8cc4949f2f242ef85f71e29289e3da87b90f661edc6978d3118ee2934350862b0c06289c7974a4d8f721edc3da86c50ba618aa525c0e3160529263f2887b0fb129060f0863294771f0c4324a2980a6001a513c7250f661ed469885c30b760d441a482cf0a8a33143958d24933b0d6c1a8800702f200d402981e2916b04c40e7860d008601b46ef4827838617f2401c7b90f6e1ed43d98d791aea304c30580611a5d19de6d48da1072e36ba24bc867104d0ce63d987b9195e19dc64e844d0f6e32cc2ee87b5196a125c5f6860d0f52088433e88650f86215c40d88630f7e1f6c51383391e3e1a846308a3b14ee0a940b68a290a26038c090880315f1125e3d987b9195e1edc6598677193a177419c87b5196a22d43508c61092e32843058f0f0bff1ee43db81790bfd125e3d987b7196628ec53b82a502da19dc64e85130f7232bc2268a411492018c0308af9133a089c24b87cf0fa21efc3e187db1036215c4018122949329043d987b719661ed465a88b50d42318451d8a77054a1ee46578677193a1774289844d067217342e1840d06ce05e41d78bab10560894523c1a914871f1c3fe48b58f661edc6598a3b14ee0a9451387b9195e19dc64e85dd0a26113419c87b5196a1ea42e685c31e3e1c54305887319421f0c4138a41075e22d41b3840c94831ecc51d8a770cee32740088021144a267251dca290f661ee465787b7196619dc64e85dd0a261ed465a87a9147603846308a3d85c60a7c38a8a5310d928ee51487b30f6e32cc3da8cb50d4228f2513c7b90f6e19dc2fa8a3a916b00fc3d987b9195e1edc6598677193a1774289844d0f520a9438a886f0f7e22d40b687cf15f201744ce8227016522d601f87b30f7232bc3db8cb30cee32742ee85130f6a32d43d48a27116a182c4ce8061194128ee34e8a290f661ee465787b7196619dc64e85dd0a260ce43da8cb50b9a170c787860d0c162fb46508a3b081a00fc0308063133a2be445a82a5053e29dc51ec0e118c128ee25a8a298f6619dc47e83790f6632942e185cd06721ecc3da8cb50f7232bc33b8c9d1452101c6504a358f721edc2fa4a298c160da476e482d81b64a2a33bc7b30f7232bc3da8cb50cee328430583391cd919de33b80110f721edc2e685c9105a28a41b985f707b128a63d987b9195e1edc659882d1756177c15183390f6a32d43d485cd0b86329434f850f0aae1c5443687bd107612641b38406905b20b419c8a291e3e28d419c87b70f6a1b2c12382411d7128d619c85cd0b864a4a514c3390f661edc65987b5196a17342e1869f25263292416c3390b9a170c4168406943f036c00348b58f6a1ecc65a82e90abe05bc3db8cb30f521c5451a886c905b1ed43d98cb506e632943db8cb30d3e1ee4657860d17da05e4411c6cb1cf519de19c87b30f6e32cc3dc8caf0f6a32d42e685c90cee) (q (ReplayFast.packedGroup 6 0x5b43ef812496731ee43db81c30bed2a963dc87b70f6a1b0c548c5d30c5924d63dc87b3126a177455249358f721ecc5488d06923b177c48e459f892a2ce43d987b70f7235d458985cd0b7624d45c4859f088611446a089d7016a10d25c4c5cd16d3170c2044b458b661f6c4388854926b1ecc3db8acb0f7235d42e685c906ba0d6c1e88d0b089a167c06489d7004229b433b459f8f6e1ecc49a8b13007e167c02c800701ae29bc64486a51689167e3d987b7159614442cf855709121ea42e185bb1616039c17480cd1076057c2a08d630aee35ba59cc59f0f6e1ecc49a84951626155c2e685c306ba2ce458582e916d21a9464480d3000e2e6c5c48409173f00ec0524b9b8b9a170c5cd801108121ecc3db87b91aea00fc02d80550276304c4eb87e9044211440598b9d8f861f425cdc7b30f6e1ee46ba87a90b9a17242e185bb07a2342c286844d081200fc01d815f086a161c6a04b998f8e213a5b4c7b70f662c4c24a8b3916160ba42cf85570f5217342e1875f11021f143f5813b007e10225a2cef70f6e1ecc06680cb10763c2471b84c91ac52ce63db87b3126a170c1ae835101a24d422cfc7b70f6605ac0b68b0b15962a3c06e8d850d4a322224acb1309121edc3d985cd06ba0d6c1b0840306f22ce424a816d02de2b2c4eb802b019112563d98b390f6e12542828d630a222b2c2d6859f06c212241bc8b130806170c2dd8b450a82151423d931a968b20ec2e485bb168a13fc27c869709092d163d987b70f7235d43d485cd0b920d741ad80ef024e042c08480c907ae0ce45c489d70bb60c34113867d02a2217c50ec8870fd920ee2e485bb019a032c27c44958f6e1ecc59c87b91aea2c4c1b385570f5217342dd8b45107612545b485b2892b2c4c1b38b39168a100c2e1835d06a216840a285570f6e1ecc3d485c30b762e646b785410a8a119c39284950eba287441e4b9989121edc3d987a90b760d741a4935d0afa358c5c4816102122e3606580e696d3110c2288d4113ae10cc21a808b16bb180432d483b8aae1edc3d987a90b8616ec42987bd107621e424a875d08ce1c9429f85371add2d163db87b306a20ba41738b0b26be304a59cc48916260d9c1f285570f6e1ed43d4869f0a1e126441d883d0f7a1efc429887d0ebe0cdc58187a91dee0f7c20884170b652c4e2448b1316330d841bd4b159dee1ecc2e485bb019a032c78484f91c6e13246814b13925e1ed43dc863310461edc3d985cd0b7620042198b190d3e1a946a08c89162a2c4c76784191dbd2c662e685bb08661ecc2e48ef71dc23c9c1b4841919ea4b341e74b158f721edc5164b138f6e1ecc2e685c906ce0da41e78d0a96230494524813a961f0d740cd8113011a0292497c92f0f6a1edc581c25d0d95299e12f86de93eb0d741268115011e0292497c8230f721ed43d985c90b76122425489f506c6175449889370c56182c7788eff14d213dc79084c7125d27d64fe8a5514ce27d435c8a89835e0602534c7b70f661a3c37984b908d927d64fa84a914aa299c41187b90f6a170c1ae8351149a0ce44fe85d30d1e1ae43158a6914e22a2409380cb26ae0392544c5c90b7613ec5448a7294f71edc3d986f4949b1edc3d9835706920a24145868f09ea1bca4faca550f6e1ed42e685c914f60f3c526868f13e9293652a8a67147a12a441185c90b760d5c1a484f705160ce45568a73151229345344aad824e2a66065811694f712a452a8a6710461edc3da85c90b760d5c1a48a4d04ba060436281c3035e1a3c14584f714f629a419c8a891e2e4b2477c4a898f721edc3d98a8894ab0d8452a4a679046299c5368a9914ee29342e485cd07a21edc3da825d0d961b14254868f14f529de33b83a514ed29ee2dd85c909ee1ecc53d8d0315473bc477f84c71e412a665338a6d0b9217341e888231b423b3c76d839f14f6293476e4a7b8f721ed43d98d0d0c16341a533c7b70f6a0d5c1a48a99149a2ab4551825d0d8a1a3c7718a6b0516299c7484a718f721ed43d98a7114f635da551caa315f30fb44114aad90463abc1f68eb8955714dc2384aa99dba2a8e0058db294d33ae47908357069229a254cc8230b9a17241ec8a4d15462a62553c25d03012a962f18bdc95470d6c1a4835106ae4ca454783630d3a1edc3da85c30b7609740c186cb0d8a0e44254869102160ce40f1803f0a862a8c2ad8aa50c1639b2552c7b90f6e1ecc6ba8b09190e0a6c1748a4a95471edc3da87b31af2322c6b88b0d05360b842a98a4a953317342e483d906c61edc3da85bb06b60d4412e81830d961b141c884a90d1e13ec065800701ca015c0f14a4d84ba2932549c3ed1dc52a462ef8bc4951f1edc3da80df01ba1b2a53cc5cd0b920f643dc87b70f662b1c5658a79152d2a360118dae95171ed43d987b71af21ee46bb85cd0b920f6468685dd004236ba544ca7d0c1635d4543c6d31abd29f63db87b50f6635e43698d6494f7183c60a4a718f721ecc5384a798bba19dc76d8a7787323bb22fec7b90f6e17f43d98d75158e2f7468385e3004a36ba539cec525523aaa538c60b0c22303a537c7b70f6a036406b86ca94db1ee43db85cd0b920f442fa4a55896a0dea528c2870df1293e1e58376947b1ee43db81b90bed26de3e387d4923b007c6d748b5854a2042411c82304ba26da411c9b7116a091c3db87b31a5e) (ReplayFast.packedGroup 6 0x16c4e98823089602cc10c822318aa2f740d7820a829f1ee43d987b51aee157c22787a90a2605ac42985b30b06357c40b87cd05d217241ab80b3015e0044010814f158e0cfc97d829b02160ce243fc7b50f661ee46bb87a90b9a170c2dd835d171200fc02d8059007601546078b09014a274c20382e70abe2e1422788751ad61514301862c90eb05ac2be815e90c30a94388812510ea20be42d87de9017086c33e470f892a0b541cb859fa4fe3a6a16ace9703e23bd2011c7b90f6e17342e4802307a217d416a44959dbe07c474842d58b92173401183d10b3e12543dc87b70f66170c1ae835b0bfe244c6838d0b19f612dc066870f1e2a1a8463680e114f20b545e2891d135e032494580c685ab008c2ff85c90b9a0f443d987b71a16167c3878f150d4231b43dc87b502f20b54316470f8b86008c2e487b30b9a0f442ff87b71a161ee43da893505aa18ac31685a583c2102216ac7b3092a17242e6802307a233ec3db8d0b0b3e16ec300843319ea0b5463686a125090b563d987b91a0e1ed42e685c301c605e4580863317ea05ac2af82e90812088401f81d725da11ea011c7b90f6e1ecc2e685c90b760d741ad835706c20b541eb837706f2100c06480231aea342c4eb85a517c20714405882f1b5221846dc86010e1e10d432c48618f6e1ecc2e685bb0c6a10642198d40905f0e7c72c480b86b61edc3d987b91aea17342e483d71a160d7406489d7044e05bc22687a91b5e19f4010886115961ef407080df0fca322458582e30abe04da2d2c5e11519008e1b085cd0b920b541eb83790b76008c21a84330c020d5c1ad870f038a1692387c7b90f66081c32d45a58f721ecc32d8091143e0602011c7b90f66008c1d4c6010cb1008e2cf82d50b9a17241eb836106f20d6c1ae8377080603241d487b90f6e1ed43d98357004607142d2870f1a0e26bc0b78227101618ec61a819308323bdc35086ff18da3be40bc8a910de9202e3d987b91a0e110c3d48f271dea19e43508709082e219463687c301c6215c580855f0b651c3e3dc87b30bba274c387839f083236e2387c7b90f663bdc6d486a10042321c0708ac68b4b3bb420c8f1287531ee43d98cf51a7e27042ee8daf1e2a00843508aaf01c231ea011c5cd0b920f5c3d989351dda36bc789841919ea2f3c01189c085ab1ee43db85f5092a1ee43db87b50f6617342e485c30b760b546a9817b094e208c31588010c0610cc29f8d4107b635ba16ac5db092a1ee43d987a90b9a17241ae835b06ae0b541d48a17080605ec0648d511a96271c0b78451044e19f4430886310ca1ef43df87c310f21f6c437881b0e1e31f42d2882f10160a9414d8ab70672042c97d480b8f661ea42e485bb0e261b3427f80ef0242202c55b482f8f661ea42e483570a2e1c3455b92fb10170374084810b160e2dd419c82e9061a0cfa2d2c7b30f521c3c63e85a50ebe0cd41748715160e145c40545a58f661ea42d2855f0e2a2c1c152880b81ba2ada387c6a1053e202c2d287148753176c1b0859f0f721edc3da85cd0b8616ec1ae835b07ca18cc1bd862b1002129c30184330bee14fc51589dd0f7a218438780c902f20ea43508ef71e4e106496643a98f721ecc3d489970752321a387c7b50f720f94520447b85d204ea16ac49508f6176c1b383610f721edc3da87b30f5217342e485c30b760d741ad83490e1e05ec25388230c6618ac400855b0c0610cc2fb853f145627743de885310c229dc0648053007e0fdc41780070f86032c06d887f02c2202c6428b3f02d20b5253bc5090f721ecc3d48a770afe16cc0b7833d0cfa274a53bcd39138205bc16a49dd8ab61ecc3d48879101627741ed817918f528ae3dc87b3089210fc69f49dd8f6605e4642470f89720d843dc87b30f5217342e185bb06ba0d6c6a8837b080603244e3816f08a2089c33e88650f86215c16a8d4f0a8219de066848288f7176c3dc87b70f6a1ecc3d485c90ba617dc315862d02f628946a889c708a2089c33e886110c61ef43df887910de11ec33b8d4a88f71ecc3d485c90b7611ec27b86cd0dde05e419c8c7d05361a84387447b8f661ea423d8d4f02f2154463e880b8d4228aa33bc7b30f5214240bc8c7d0d420a7c38a42d58aa20b522cfc4950f721edc3da87b30f5217342e485c30b760d741ad892f0b3e0d8425a840306f235446a986c301920f5c34786910d26271c2ed84f70a7e05bc22882270cfa352c6a788650aa21f0c42b82d48b3f1edc3d985cd0b920f4453685ff0b3e342a2ffca770cee3b3c1cf8eda8b3f29b42e485cd07a224bc34e87b90f661ea41ad835706a20d24683859f038a09744fe818318da1a44512829f05c6094416589af101632f40b782270f7a4d9440b8339067e064c1828c348b3f17242e683d114da24d476d800b1b5d12563db87b50f6617342e485bb09122c4c24a859f0d3e2ce41e885ff0d961b0c5368aa50d1e1a4c0bc84f7126a3bb476d8daf1e2e3bf41cc84c71a0517fe2e485cd07a236ec7708ef707322c543dc87b51746277431681790bfe24d478a49dd8f660d441a489dc9673167c34f8495162612243dc87b50f6617342e4835106922ce41e78ba11e2a3b8477b8935072e2c545d181790c5a277630182cb13ba32f25d1c35101d64d7c0c14ba18f6e1ed43658aa502f217342e1803525a202d42044b9b8f8a))) (q (ReplayFast.packedGroup 6 0x173410b85c9043a0f5c0cb819905ce2f7413b8b850f6e35d40828ac7054a145c0b687b51aee1ea41ab83490d3a043c14686cd0d1e1bcc38886c3071221bc1b98d3f0f7e208c2c3843f10aa271a087c0a5030a1ecc3db87b91aea041456382a50a2e05b449880ef021e274c00f8223024606943ee86b990ce1fe2087c5cd06ba0d6c06389d72516043c126421d85ce053c08280110062087405a887f029e1ecc3dc893102fe01749688b0910460dec35c87b50f661ee46bb82e90abe09dc5c280a50f6e35d40828ac70a2e00fc49887a90b8616ec1ad8349032e176410886050caa14fc51588751ad50b9e0a782170f661ee45ee80a50b9a17241ec80110332087434e82e68bfb05b458842e78f661edc3dc8d75020a2b1c28b816d0f520d5c1a481d710c21b34146421d8f661ee40a78bdd04ee2e1405281850f6e35d40828ac7054a145c0b681d7024a28cc3ee81390f86303c3fc821d0349085e08280370bf904e605287b90f6606643668a6b17ba09dc5c287b71aea0414563851702da1ed46bb89310f5217342e481e1027203cc6af86ef0bb2085c6a8869f1e2a218449a8011003e0f644e9806106f5085e05287b90f66065c5ee87b71aea041456382a50a2e00fc49880db105a001c32a805300b634fc4e98823087e007c111891c82731ed43d987b91aee38dc09c87571c65075e3d987b904ee2e143db8d75020a2b1c152851702da1ed46bb89310f520d441a480ef0196048400387db0f7e0b2440c8ce105ba0c1c19f8223043a274c0298c0e829f1ecc3dc8277170a02943db8d75020a2b1c152851702da1ed46bb87a902f2303c173814f01de032c09081130fb6064c3df8c5510320c4410b833e829f1ecc3dc825d02f2303c05281af14d609dc5c28105158e1ed46bb81d7029e35442ab81390ffe27720a7c7b50f661ee46bb8c0f05ce09dc5c28105158e05b401f89310f6e35d406d80e3000e2c244f280550abe04ec1b989d30fca341c10f887b029d28ce1ab8349051a0ce40788e371c621bfc71d41d78f661ee460787b51aee24c43db8d750b9a17242e1835706920f640eb8d070d3e17fc6a88391071e12dc51984e9051929e63db87b3271129de3d987b70f7235d42e485bb1c7613ec543487f8f6e1ed425286930d851ffe3d987b9014a0d441a4819318aa071c4cb41d78f6a1ecc3dc8d77181e0b9c13b8b85014a1edc6ba8105158e0a9428b816d007e24c43d485cd0b920d5c1a483d91a0e17fc1c783911466064c62a8311042e0cfc40b88190f7a1efc3ff886f03ae1c4453886cd10460a3443f810f000d28ce3da87b30f7235dc1738277170a02943db8d75020a2b1c152851702da1ea419c819b01e20c344eb89d3043e008419f81231032285e43887da93af17341ae835b0116031a13bc44f0f661ee44988277000d22e6584855f08f62924090444f86ba2e7a13bc5bb06ba0d2445c40a58f661ee413b8931256a1ee43da87b306ba0d6c1a4803b13ae082c0528c55170a01c44e9805500a6208c3198a71089e3a7a13bc7b30f72041456382770f721ecc2dd835d06ae0d240b08289170a2776078833893af1ed43d987b91aee170c2dd8351069200ec6fc8c1d059e151470e8ce10e5635aa13bc2771c4a1ee43d9844f1bda275c62a9283085e197a4ebce25089e37b43d987b912620d6c1ab8349041a10bc1c786590c02275c1da83b71c6207146c981a117b9275e71985cd0b8638b42038af8889f1ee43d9835b069201bc22742779c4a1ee43d9835b069209dc6f6844f8416275a13bce25020a09dc0f2844f020a02d43a98030889f079471287b90f6e113c2fb8753833a063213bce250f661edc3dc8d75020a2b1c152851702da1ed46bb87a918aa277422785db250607b40f3865b0c0218147198e3d0e9a1d4c38a8277067d277603787b30f6e1ee46ba8105158e0a9428b816d007e004405a812313a61f6c10c87bf0f9e02b24ebc1ef18a904d63dc87b30b9a04d432f49c78ab616ca48ec16d1465113e2e685c906b60d5c0e283d70bf904e63d987b70f7235d40828ac7054a145c0b6803f0f6a35dc71b81210d3e1a843ec8d51190e1ef407187e508f62c22082c03f089e041407787b90f661ed46bb89310f6e35d43d485cd0b860d74003803b123a02945848b8502d6157c174847b0fce1fac3df87c5107a22044d781391cf61d7c19c892f0c12042c2038d5f06ce12d428484991aa126be3da87b30f7235dc3db8d750d3e1a846a880e1190d04163dc87b30f6e35d408281031abe0ce437c86d31d011f260fb8ea482731ed43d987b91aee0ba42af816b0f52170c2dd830d02721f8c3f587c90f8a1fb444081510eb615f439285451ad5203e443880e932f0b24670444f86b60d5c1a88349089e4ca248ec7b50f661ee46bb87b7123a35d2227c7b90f6624c422780070f6a1ecc3dc8d770f6e35d406a80d31aa21b2c34f8e7a889f0d743da87b30f7235dc3db8d750b760d2401d8165170a113c584891d81be2a3c02c80571aa2208c3198c0f0d3e244e3088f1e889f05a401f87b50f661ee46bb87b71aea1ea41a8855f05d211ec3f287bd102e113c607891317ba0a8c10e833f061a0c1c19c930b19c1244e3d987b70f7235d401780291a0e274c10f814e889f1ed43d987b91aee157c0b4803f08f61f943de87cd007600441ad834900a6) (q (ReplayFast.packedGroup 6 0x6e406389d9007e028c11384510f6e35e428b82a5123a007c5f1811d069216ec0b18b8b019620ec06688790fd61be40c9843510c106e63da87b30f6e35e40518011037217742ef8d0d17c60894017802d159a2764152851708a224743d987b501461edc6bc81b90bba34342ef8be3005a276401785cd0b92176c1e78225002206bc43786350bfb00fc05184510f6a1ecc3db8d79159a145c152816d0f5204943ef885b10d219e44718b0d0f8a011460a8d3102f20dcc47180ec83731ed43d987b71af2209c3ff88271cd21ecc3da85fd13b205bc00881b910b61f7c3db8d79125e2f8c0178a53159924be0ce8a2283731ecc3da85fd13b2209c73485a7044a00443db8d7901461ea43fd88690cf618d4437818503722f8c15181a68bfb209c11280110f6a1ecc3db8d79005a00ac5f18acd0b5b0a8c0b68517024a1f7c42d87fb0351169e00887b50f661edc6bc80a306ba17341ad85ad0b4e114422489d91a620314016802b00c2017c01f8be3159a305458682a305ca17f2112c0a30f6a1ecc112822717c600b44ec486f8b9a16ec1ad834910dd244e0b18b8a904f1ee43db88271cd122e6038820b18b521e63db87b306ae0d24066883b05121be43f2486f8876084c430486d8426316a430c7b50f66350c0518c5b0c761ed43d98d430f72316c32f80751c2d20b642d87d29033089c22880ae902f1edc3d986f2901b1a3c37947ff85460a945f1802f15991fe677e8e31099235923f6c4b506f10cb696a832d01491fae0a387e50f7f032c08a432d925e016c3df413382de01cc2c380af0f961f4444388670fda1fa40a9832d02651efe3da87b3126e001c3da87b30f6e0d742dd8349019a032c0b08b8b0fca1efc73047e58f6a1ecc3db8d790b9216ec1ab834909f60a346b283390da603dc71d47bf8d1e1efa23dc55f08f61ef43af47c789d60452098c7b90f6a04c441147c581461ed43d9860d00862c323e1c363076e0dda3dfca6909121b0a3dec881099f216c3f5432f8d1e1762186ce750cca39a2054c7b50f6602a2173c7b50f66170c2dd85450a82180c34c874084ef220c0a982238f8e1fca10fce89058a392210ec3630b9a170c1ae835b0816208c0d28a71019202146ef838f07de0edc76e41a58f721ed4411863314e206920ebc0a30f6e1ecc67285df176906963d9835b06a2377c0f181a512ce01344c541a5808a011c57a40a58f6e1ed42e685c3125e102425a8b0281471ee43d985c306ba0d4405280a3028a2c22087c3b7006502a63018744814702943da87b30f7235dc3db8d750b9a0d741ad835706a20d2405180ef021e032499489d3158e02a441180451b1a007c5ee892f1bca1a846438179026318cc5388dde81531ecc3db87b91aea0d6c1a4835106ae028c077810f26522b1c15285170b9a0d7405280c913a61ed46bb82e90abe02a434f8d5116aa341c010814e815302a42e680a50f661ee41ad834906a20d5c05180ef021e4ca4563835d0192274c0988dbb1bca008400f80431a0e2f746078b55264d02a62e680a50b86102420586090f661edc3dc8d7506b60d241a88357014603bc0879329158e0a9428b835d0192274c3da8d7705d2157c0b587a90b9216ec34e887f0ebe21e43de885310da1c4436684fb1abe132c2678ddb1b5602a42d9410f8f6a1ecc3dc8d7705d2157c3db8d750022075c6a8810f158e145c0d2421787e6373a0a7c16b029d043e3da87b30f7235dc174855f02d61edc6ba80e1190e04dc3f387bf101a043a0ebc7b30f6e1ee46ba850f0f6a35dc34f82e90abe05ac05287a90b9a170c09b87e70fd61efc3e2883d110212643af83670812208c49783f51bc906960b582a5029f04945248136827701cc708413986a20d2416540238c12008a087c6a1053e0942051c0a30f7a1f943d987b90f6a35dc174855f020b05ac09b40a782d604ea051c7b30f7205ac3db8d750fb2028c5638517054a0482051c7b30f720414643886d0f6e35d43da83570692028c4d780e11c6e354428780a705360ce4146868f0d85029e1ab89af1c6e0d243d987b70f7235d43d487110d9a0a3419c8a1914ed028e05287b30f7217341ae835b0146274c09380c881471ecc3db87b91aea04e46af850910a61fbc3da8d770abe05ac05287a9021e0cbc14d8339020e049c5c285830b66055405380a31b19043e43687b30f72041464387b71aea04e46af8509021e205c3da8d7705d205ac3d4835106920cfc4d787110da60ce40838b85060e265a087c7b90f66043a09cc7b30f72041464388170f6a35dc174816b014a1edc6ba87a90b9a0d741ad810902162e1419c829b061a0cfc09380c913a6043e111821f17ba05e460741058f661edc3dc8d75053e1ed46bb86a105d2157c0b58251101a1efc3f38136814b1ed43d987b91aee1edc6ba803f020a2b1c0b68517054a029408788b8814b1ed43d987b91aee1edc6ba80a5190e1a8413b8b85020a2b1c1528517007e1ea41ab834901de03c419c828d0d9a1c4443687bd0fca04e40878b08827305b42af847a821f1ecc3db87b91aea1ed46bb80a5190e1a84498810f000e29bc73d410f8f6a1ecc3dc8d770f6e35d40528c870d42015c02c8c0f0c66208c4978912814b1ee43db814f0bee1ecc3dc814f17ba09dc5c28105158e1edc6ba80a503ae05fc09c8a32814b02943dc87b3029e) (ReplayFast.packedGroup 6 0x843da87b30f6e35e4051835d0b9a17241ad8351019227640908d310266078c09783d91a1a17740bdcedb07de3772099c7b30f6a34c460a8047026104be2ed87b30f6a048469885cd06b60d7406489d902de008400f806f01461ea41a48609146220044348a6b10b608343e98c5b10320fbc24a41218b9a2da4010c7b30f6a170c00f812106a20d7401d8145161a17341ad87b70f72008409780c913b2028c0b5806f0f52176c0d28609146221a442d87d31032010c60a80451a6200043ed85c9026617dc0bd817901d506962e685c306b60d440f1840b034904ce51a8020825f0f2c2fa41218f6a1ecc49b800700421f6c3da87b306ba16ec1a883490196033441d816117161f9440b8695059a087c6734021803e01bc3da87b30f6e35e405185cd0b9200840978d550a1e04842ee85df1a1a2f8c1eb802d005e004411289d9159a05bc22888b50161048609080210f6a1ecc49b8eed0266001a097c021025e06e409087b50f6624dc00341b99dda1ed43d981338196033441d87f8825f008400f806f0f6a1ecc3db8d79014617342e485dd0bbe34345f183d706e600b40088225005e34c44ec8acd089202a60b780a88243008400f806f0f6a1ecc3db8d7901460d742e685c90b860d4401d8145161a05ac73485dd0bbe34345f183d7005a0044112802f13b22b3422880a9854a145c40880b080431f5400f87b50f661edc6bc893701460d742e1835b06a20d241db8e690bbe2f8c010928b000e05141648ce7043e02a40f1821c81530b9c054402180020d5c3da87b306ba17242dd8349019605840978b8b159a05a471087b50f662e2c00f837d06ae0d240788583196a0e249ba809c803f1ed43d987b71af2028c00f8d0d146a06e200fc40d0266007c1da8021001637fa010c01f02660ed401087b50f6624dc2d680cb000e10342e6835b06ba169c06389d906920284090844f11722e2a090c00b1bad007e010801f0f6a1ecc49b85ad0196001c20685cd06b60d742d380c713b21edc6bc80a30b920d5c1ec81c517c606040bf85df01c2382c1bd80a100b63772010c5cd06ba169c09985c90b760d2453583d902420e240b18a6b003e1ed43d989370b5a032c003840d0b9a0d6c1ae85a7018e276419687b71af2028c5c5811b050e0084050807118b6064c5f1818102fe177c0708ddd00b60dea090ca6b0266007c2d687b30f6a17341ad835d0b4e031c4ec832d0f6e35e449b8d430726042427a8b8b00e6008670c8e0b0dfe386a00fc7b50f6624dc2d680cb000e10342e6835b06ba169c06389d902662b34010801f1a1a2f8c09085fd071221840c98b0e8bfb032c4fa41218f661ed42e6835b06ba169c06389d902de16b407787b71af2145c15281210fbe216c434840d003e2f8c0518451044e1ea42dd8357069207142ed867b0c6a084c21c88608b5b10343d987b50b9a0d6c1ae85a7018e27640b7813306fa17242dd8357069204bc0b28acd1716008400f8d0d17c6160c1c48d4310c201cc6f680f118ca32d22c1c7b50f661edc6bc8517054a0cb41ab83491aca03cc2c18e3702421f5c443883f09ae1b3437f8a7d1c6232d45358290881b169c09987b50f661edc6bc835d0b920d5c2d6812f159a145c152840c8b5b16b453585fd0fb70ed451a45fd8b5a17f427585fd0f721edc2fb819d1b361f6c6de8a7d031d1f6e34b88168bfb36841968dbb0f6a1ecc2e485c31b5612dc2498d548b5b0cb46dd87b50f661edc6bc80a306b60d5c6d785df0dfe2f8c6de81c509ea2942206c0a30f661ed42e6835b06ba169c06389d908a2089c0b787b71af20d2408e8125123a1f7c42d8869081a176c2ee85df151634345f185fd0c6a08446c887b30f6a1ffa206c0a30f661ed42e6835b06ba169c06389d908a2089c09987a91b5e19f451a83b50819169e3da87b30f6e35e405180110fd608942d3802d00562f8c56685df0b59169e3f58133076e169c1128011065a1ed43d987b71af2028c3d4835b069227640b787fd0bbe2f8c01781af159a1f6c75482a50a2e049448e8e190fbe103442d8869104e19e23edc7b30f6a1fac3db8d7901461ff42ef8be3005e2b340d789d902de04cc1db85a7044a00443d4835b06921c2c3848125123a1f7c3ed885b10e221a43e780b1081a19e431a82130fff07dc62d440d807e1ed43d985cd0b861824471840d161a011469847fd8f661ed44ec816f0fd6169c11280110f6e35e405187a90ffe18d433d886510d6219c41087dd0ffa21b4437cbe3005e2b341528a5290db0a8c0d447ff82661fac1e0835b06921ffc0d78211032d1ffe7898e0b0f6a1ecc1ad83490ffe3a6a413c6350fff07e443647eb946a1f5605187b50f661edc6bc8d0d03731774734413b8d2e4a62099c7b30f6a17341ad835d0372031c4ec85c9069204cc1eb8a6b10de082c09a413382661ecc3da85cd06b60d740dc80c713b21edc6bc80a31a1a177451a8e0b1b5e02846ee41338f6a1ecc1ae85bb0692244c3da87b302762c3401f80a30b9a0d6c1ae81b9018e276422882270b7610d40998d428f8b145c228822702de177401080b3075e1f54410882a82771ed43d9893706ba16ec1a48163171604ec00380d10f8a2b3209dc7b30f6a17341ad835d0372031c4ec80a30f7216ec02b8059086a30543198d311a86183c09d47c58f661ed42e6835b06ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd8409841a58aaa0692405c7b11015008e011801e85bf1edc16f48218f6e4cba38ac7af0e291c4e3d787128f0f1eac3c347898f561e223c1c7ab0f051e163d58784815b05bc05647118f5e1c42059c16f016502be0b780ae8ceb1ec433a467d8f6219f2092c16d0249048e0b681228eb71eb43ad475f8f5a1d7a3aec7ad0eb919e63d8867890132084404484d90b62132414c85b10511fc642d87f0801f219c007483790ce20da421c871108520f6438883c904b21c441247bb90f61eea424c87b1091204e43d8812908f221c42345b390ba16ca429c8570b65214642a85b2903b214c2d9481b90a216ca19fc81d067d1f0640d833e801f1f0400747bb8f76003a59fc361251505460b4815082a705a40a940b182de02c20aac16902a9160e2c685828b5b1ecc2d6435d8f6a0d7259cc7b7266d17f60bb85fc87ef05dc1fb412f85c604ba40cc16f103104de2a981368cef0d9433b426986c209a22a5c1730a950e360b8838c962b116c5aa4b138f6a4c42588c7dd25a503260bb80c8818705dc06140c782ee031a1bbc36106ed03160bb80c4828b05cc0a2416582e205920b0c17102c11a2e3dc868a8d131ee434446878f721a1a241c365090512061b2848088ff0d9423f4b0f8f6249ea1bac36106e90e461b18390871f0d8c1c7448586ca1212243c365090d1dce3da87728e471edc39147a78f661e9a390c7b70e411c7e3db871e8e3b1edc38e471b8f6e1c6a0b1c17102c51e963d987a48f471ecc3d147a18f661e823b8c7b50ee11dbe3da876e8edb1ed43b6476b8f6a1daa1eac17707a9293e1b08a4e961b0be49af438b86c619741c58663072a17923fbc8710fed2c2e3a587469613198c207865c903f0cfc2d99379103d2c1e2f48b038cc61972430c6df08e21dd42968860910b1dd429685330e921e2415d88850396221c0e98815902a0cfa580c33f1042207a57cc1c7032129b601d80b500d1218630287450e96185421ec6630cb50e4e1b1842f072510de122886108e1085621e85b9086d083e1078345042928f651e8a6c900f221c4034acb897211c2563c0cf0519205e3db87b3014635042ee8cf48fff1ffc4138816954b028c3dc87b51549205e3da87b3102d2a9666487291a792a4677a8ef91dda3bec543877701452a3e12f8190951b13441c34a8b966201cc4c94a879dea19947784a7d8dfe1b72422c83710ce2112489c7b9122629f42f185df19e129f63dc87b71a7617846794a778f721edc5c88c450bbe310a539c0a31a82177c5e74a5394a63ca24d7c7b7135d244e3dc87b7122529be77d8a6f1e6129c65388eaa938f108420d8ef4935f26bc4e38b950bba2e3a3e4c1ef0f9129c674b84c71d3129be2638f0c94a73bd42638f0694a314dc7304a498f6e1ecc0518d6f0bbe2f6251ac5c30b76151241dc83b104e1ed419c883b0e5232aa519c7b90f6a028c6b4872919ad28c63a6873094571ee43d986c093eb1ed43d98d0319fa1c9c680486d8f6a1ecc436882719aa1c9c669486d8f6a1ecc4368cd0935f1ee43db89ae93cb3a9475f826f1c6927766a08c450c7234ea43cc7b90f6621e462049d7881e274e0f2865e926324c47128a7304e63a2a41fc7b90f6e1ed441f49c78bbe178461949af98a22e4c2f18c3093571f743dc87b3199218e4666499784be091249ac4b9070d24c6539827104f238a2497c7b50f663124623891d8e4e0f8a489cbcb179a17745dc48e384de091245cc7770c8922d63dc87b7188a310c2ee8c2890f334d431c8d3290df3a641388eb490db355c3948d5890cb09c40c848618daa1cca41fcd7317b6178c682483b8f6a0ce464787271925209e396872b003d205e3ff8d390e5234da408cf1d08323bc2400d3030c591ffe3da87b3198e33343938cca8ffb1ed44118cc30e4e32fa3fcc3ed1ca11fce5f3863717c91fae1ad806f069208441a882cf0fd61fcc60f81f71ce91fce2108e748fd71ed43d98e7503ee108462487eb188d1fb60ea81ca8fd71ca474447e59bc60fcc78e47df9bce0fcc79147dd8c7a18ec05147d5809a25823e9c07300ea2cb23e8c8230f721ed4687863717ee1834689444f889e1ee43da8c4316da34f403889bb00aa014c687861118051b066148cf50c7233c235acb29135519ee35a85d88bfb08cc06245ad8b1e1e9a2d3c59509ed0f56232823b018d0f4e1e985c707a9160e22984348a1f116c2b185d0892b17543f6440d8f6219ea1fbc46301890dee10d867886bb1b042b5876e865b08cc0f142778aa21eb42be816905ba1cac18382770eb908962da85b90815087628d859308aa17420dcc6010cc106961b4844707ed05ee395823d22bd04de0b582db026d04ce0a8853917321fca098c62906f504be3d685570d4a1d7a090c69306ca03342548484804302ec0dd8034803f008400f803b0f6a1ecc49b835d0b8616ec1a88349000e032c06682c902c2339c5c5821f0fca1a542a087428043170c2e6802108121ed43d9835d0b860d6c1a88d310242078c60a8131009a0514586412181461ecc3da8d31089204843db8d7906b60d243048801025e2764099802d038606bc686820d0bba167c62d413380421ed43d987b71af2028c3dc8be30bee177c0bd412f8242004400f806f0f6a1ecc3db8d7901461ea40b7822701621f4c3e8885b10ce21a43ee8a310bba177c4378d0c8243) (q (ReplayFast.packedGroup 6 0x9d60f7819084cf09d4133881e9a730ed41c84d3788da0db41c24d35981e33ba697cd25070e46ea695c3db08e134961f683de97ab103c5ea4d0396b20ddc28c85690ba134062fc85f5056e33fe28e871e99fb14b42384bd587be0f945ea837499eb06840c64cf3872a12245ac4cef97aa2d62670c1ef039133569318cb32485334e36e86d70f560c3c5da8788998b02d401a4cb5898e132c911912107da0f842348371072a0e947dd81af1027049c01b402784da2f146009177098e2e2420b8caf07c214bc4099177098e009a657c3e507b62c64244846a96270bdc58948139026073c0bf819d035e334c37f92631fae2e961cf83849027185c66285dd0bc2334a013c7250d222f041b08caf039e060c0bf8247033a06bc66986fd0f5e1c1c236870509122e940e985e90cde32d40e688130606207c0b7816d004e36d2669c3610bd60e54668cbd506f133361f08ccb88de33261f28cc789122c62600cc0122d20fb41ef840f071e0e541b8800b09263e048ce8c8b84ba2a2262ac3ed22d1300662a8c01233a1bfc36e8be1191533165e092e10392072c30b861903ca0c1433782dd032e06742f58cb78dfe1c143838f25103d300662a87250d22328c2468cae902730044094cb583ca071c0cd825f0dbe08fc1898ebb103d32be5e081c9039607940cd825f0dba1bf4600861905ba204a651c3e5193b2f5458c4c55897212f41c8824d072a103c1ef8c2925c207240e581e5060a065c0ce85eb0bd21c1c3388e6f18aa0af48ac4c29839e30a4649c19d02fd2f161368605178a2f9c0f282070392073464e8caf0f5e1bfc3828707192612348bc8ca319670e5c1c24c939786324c83f4caf8dba2fb4654c25f033a0662651d22510f642ba64ec60517ce07940e681c903a607441038bbf17c21ebc37f87050e0e39dc83f8c9322d60fb41f083df0a6614bc20a881f0582456a649ce7703a607440e7817f033a456c61482c107c20f7c19f85330a5e105442c4c2987ca183c1bb83950bd12f1630284c7192632745d48ca107c20f7c234840f22f245841b88bc50dfe0e940e786ab18523de2650c3ed22c12ea6263860522f21bfc5c983e107be11a420786ab17522f125c9c3e516320ddc2448395172532766198605178612448b083ed07c211a472a8e5906e232341d28f78993706bc0be4c99848e325e37f86aa992712e45df8391049a0e54207842b085e0f8c1ef846907e60fb45c98e7b1cf240348b59381096230aa647c41b07bd323654481af04b2065c0cc831f06bd30b6607837684db09b48c64bd5891211b2136c26d0c0a45cc2638be7040e2f525edc2a905191b6e34886050e921d1c3ca876506bd124612a9306891b073c96a426da2aa2efc3028c2d1cc6463c7338bdb03a2074c36d8be708da11c41368265040e12342488533103e41e420a8c54985b12e4616824c9917097c58e819a9913117c0634c6584ae060a36dc1d303a22efc1b18c330c0a398c8c78e67185a0e3c346865d0cb2081c3ba824520f20b046448415083e1b6c380870318c932261ef860f0c2234f4643c7350bb130b6207842b085e30b41ef4c7b848e060a632c81f0a5e0fc41f04c5587be0f8c1f883e90a66207a620c7930cb130fe15d81ca985b399473483e507da30b48b24c3383fe30be0d58196985b2c641bb84b1270130ae2008b18985306bc123817c982b12c458c41e983d20cfa609c2470485303e1ca8384980311b4120848917ef091c3634bed8dae179c3ba86630c1e2e3c32c4be78336065c12f86df0eea198432d8be588ae2f725f1c40f0dbe1dd43304be18dba097c0cc819d0bd6179c1ca860f102b2e3c1c748138dbe1b743d583090e0e0b1c9798813102a22242d1878897bb08e44f14a678eea299a21ec6d90bce1dd421e4bdb8396072415d81e510c22f6612f819a97ab0e1c20d907897a70f8c5e8c4b9173d2f3e960838e979b081c0cb4b0983920f7c30b81e516112f2e12f81cd03ca066a5e4c40f071d2f160e48617160707945814bc386c21312442c88522892efe3028363098922168a1888522752ef617681e29777124c2364bad86c21762442d1470e4a2eec23684711c7e390c299852f177a44fc44291490dfe123424986dd0dae44f41368789175a2e22442cbbb08da11c4299852f177a44fc2448e431c7e18143488bbf07be10445e088850dfa1c1438386c30d8e16cc3a582470c3209040e9826d1601221639286dd0dae09b41328884978319c40e88616977f0fb41ed8b8922792ef62448e431c7e18143928363098a452437f848d09261b7436b913d04da0de43c48395111e4af442c4bbb898e44fc25c860506c613141c8824d072a103c1f183df08d22e4c8a44bb9824e039a5dac859111d2ebe1ca838e975b223c20888589757090c0e58ba9848e2e9e0e78182974b0e541bc4ba3960212342d94ba18dae17943ba86630cb12e7e207824c973311a41f04b9583aa0fcc30c4b938dfe1a9c30585e4972309345c7c40f07bd2e261c08b6987be2d561ca8b0b87ca0dda576c6a50485292e1f983de946f1dd436b48878a5a4b0243dc41b070d21d633c8a3b10a521c62968b0a90cf0d94948413382d204ca0afc16b02bd21760b5931685b3088416c447b82d611ea170c2e11495216e2a9887490af0aa4576485586ca32620c4c189146d0dee3d8837a8263) (ReplayFast.packedGroup 6 0x4cfc7cc5357828e0402669ccd307094d5696e935389a241dc8708e2920094cfe138818f03423dea99dc1cf039510f630284c522fe10f437f9184a20b4a5c7da50c9839e05fa669d1d5202e422c1cf8c55a52e3e2a513ca2718aa45dc263918d196645a262aca2703ca18243928027110a07bc83e9177231a39bc263838507360e7c1ce8b891f02103c6578417252e0f84805852f03aa334c2ee8616987f049c0194a27944e07949608c3f18aa3c0c1c28387081e43241cb839f20024a5c7bb50c9a00e459494b83991ef93c0e80191611a4a103c94b8dd580163de262ac4c722e6400c8b08d2517320e9420792971ef12e661f68b9906e130fe5138609178a22140f79075098e0e1483c839720e52be61388af9187d289e3048bc5144e22125eec27904e244125d4c4c70709289e1b0860503ca18245138ba9081e19749a3837906ee15a422e840b13c608ec94f4ba987be0f9458c848908da18141b084c5098e2ea48b94a278c0a07943048a2706ee0f941ef933f1612103c1fd81cf0cba2f740bf4a278c0a4d1c32e865b08aa37521c5c1e5071628dc62a90c91e063c1c8eb81ef218e289c6c98d39076a10a42168d02a193361430281e52676458a62ac38b219231529a5c3c1267a0084344934188ae0e3a62acbd518aa0f7c207838f078245a40058f80a193079451b8d851d0207bc51b86051b0a3a04864933b87da3494584840f039e19741c785f102fd432630290c9049a198425c87750dbe09c48a750c9885e41ca740cbbf227a0fb499d4a378362065a513d22f1a4a103c424c00b001a3f1c94b90448717289c1c591829083098c3c4438b83ca18243668605177e134c0c281ef10824d2c74090c32192349437f840f0716198425c8a36908318249a083e506ee4d1c32e842f21862e4c86444d3977e181430484d325a60fb4692840f071e093432e8661072a12e4331877506e21b5c5f386130d3e4762269cbbf0c0a0df430487250d9a4d041f283f106ee4d1c32e865b081e1dd43ca83e3269a065c0cd8be7035a097c2bb828d0db203bc28484d31082212429c534da3b22e4c8ea52d3a37a48ac9699230944f18249a68c01144d4d4615781c498031824600826ca69b18245e28a27944e22129a1c3df08da103c25c92ee944f07bc0f29343144e45a4692840f001641f40068f81252e402a513ca2707be4634207838f076e3e040d0818f04e24562513c3e50f862c641bb8489072a46347c081a1031e289c2f553438c121b345df9343269641cc1f68d25081e0e3c1ca8371092641fa9a5c605085e0e3c126865d0cc2146c34684610f260f6411c823b09f600c4084809aa6872efc30293410c120f941bb93470cba10bc9a153478d1a08e411a817ea68741e45c9907ea68318241ef8b09081e073c1c7865d02fe08e4346533f8c0a07bc9608b091fc2071c953425584aa060299ec1c3078217e299dd13d2292124c1b8846d26730e5425c8390a66f265c0cd533387be183c321533187da0df43328e210bce0e54289838f0346103c3bf863ea65f103c31e824d264f12e436f4baf8e0a2ebc2f25325872a388298fc41907c614b472893198972357a5b4c41916d14c4627585a907221154988531783ca0732988c3911ca20ef475d53078d32121424184d91d754c162138d9a8b5b1d1c3a083230b594be617b8772a5db0ab438f52eb884e0ee41c752e78d3219da972c24d0722103c1ca83df0c1e179296ec41b16d14b6e09e80e4a5a71bfc21ec1970336067412f843c8e2b0edc1c842938322063c0f686df0dba144c3c482a30e290a3e1498343051d2da65b48382a57b4af40c852c18c0a07541f98b08a57b07945f152a989720e12950c6991d514a662528b58a527138c2e8529184f24a160d0818ea5070dc42448ea8a4ff03342518484a4f7127c6154ba18dfe2e8293cc699019a129c33b848506ea13641d88eba9faf0e5440a4f258a5a12e47284f15894e2d62787c51b09fd3c262308521079d3aee29d853d0ba13aa606684849d370ed41bb4e99876e0e3c20783df07ca1f0a745c3b7071e103c1ef83e5094e0dd2740d1bd03de429a73bc4a51631399e06684869cbf1a642ec4e518d32121a724c60509892f861be83ed1c4a35ac5f087050345390e1238240972312e45c84e3f88320f7a71ec4570d1138ee37f8be09c4b07240e581e50576066c12f86df0eea18f431c8e2507c506d61a2835303fe06d471bc28d03292f561da8d39071e12e45ea4a6787c207240e586190a5a079415d874b0336299c3a14e338c0a2f0a67eccfd0e8538a60658b3e9c4b14b43a1874b0c29388633285e89bb707fc0da81969baf1c7c2fb4dd58f2610d26dac6170c26074c3ad4db38cca19041f081cd0c261dd429682bb0e961d0a6d7c3b716b1366e1d8838e9b270ed41c74d918c2619043a2c74b0eea1d0e3a285d30e8534ae0f881c90c1e34ac3214d8d8daa19026c2c3b51aef0e3c2078b0b07bd35d60fb81c89ad714cc20e83e2834719941d5878103a2074c1f881a28f0307d43c08640875719940e581c90c2a185c18281eb0ab60b740d1c3e9103e214c38384970bca179c0d183aa9ac7131c89f4d5f88320e1a6acd13f1aa710641c04d5187be18ec30b4af984e22be26a1c279032134fe3f8833e987f30fc4304af995f209125f1cbe3070d1c5638a936d1115))) (q (ReplayFast.packedGroup 6 0x5fc0ce8ddb019e451c88482790315376e34c84851ca2127c25284b925f21d0c3ba86d70dfe485a65bc3df07c215e42968bc105762fb401081c7060a4b8430c86170e96154416e866f0e861dd40668699090a394425284b9196e1b5a697ccd517da00841f28b931632129490b4ac797da45a45f680211a5e0f7c1f0840f0af2376c53381c9039e07540c182472016090413990e7019e16a459f9177083641f2533c3e10a5a0aec36681e5038e065c0cd861914ce06b43a584b90e8639441918ac69bb72f0416082bd0576119c6ed81cf038e05fc0ce8e3b99a2451a6edc52d0e4a4b8430c874b0aa21d0c29c8775108e213443b875b0dfe1b6413882651d420cfa697c3e517262c64252919c99ab2fb48c64cb59632122435647638d320d94252837907660ec459c8ebb0d8611fc3b19292995f0e5c79f4c93839e324a600c1af032d2fb65f1802097cf09cc1224be386ca181472f4bdda52e4a7c05bc0b70389134e138909d17ba408c0678b3e84cf058404e402785e608a41af40218042009c8c141ed835e05fa010ccaf0c0a009c01086090d9a099c2698be31bb606c453581ed146d2f8e8de81c9039e05fc0e18b0780163e2a269c2670c0a009c01084d3033a07245f181af17ce4d6c5f68d2500163ed4583841b040e4d625f6d35b243e2c1c969841b040e429a5f3cbbf26b63004918800b1f912f8e0e791d5237a34942078be323920e5c2f586ff25aa47625f1c605177e09348ec84b917cd134e0108a268987106c692426d8e921d042b292f884cf009c010826d1b0a07240e7917102fe060c13392dd036207040de908b04122f8a136c027004209b42619171039e05fc0c182af0c1211743028bc309a630cc65a44d3839e05fc0ce91d523b24d3437f83df17da0dfc2f544c3839e05fc0c182af0c1211745df84d30456130c65ac0b917c5300671d86ff09724b925f1c257110b398472e835e89874d345f1426d8042072205cc605040a4c3a013c02101722c2401381c9039e05fc0d89146804f18244428c010392073c8bb860904da009c6008cb502fe060c0ce81af04ba130c9218fad0dfe0e7c2f544c3872e3354260c6ff0bd502e60108b090982008405c873b098e0df430281c9039a073c0e881d302fe06c40e181c1037a34bc207841708224b0c15d84c70306091c76984c317473e2400591a8898711b4160824104ca11c429784c31d1e3a345d191c29da711c42968e410db53a0624986ac9b2b09c41204d358dfe1aa2669c48d03913346138818a89831304657c02116112f9e37f8bec88bb4d1c11c837708ba278a5f1c1c907be073c2078183071e0abc5e2c3b703892c263a98a27a60605fa260c6050c121b3405c84c1144e2c246ed81b114d607b6102819903da29ac0d884c5000606040bf849105e637341af8b898b8a173c0b98177080e019a5abc1d503912c2689f8bbf227a3494207824d071e12e41e0800b17763e3a513c4c10d9a0e2c6c28ddb036229ac1028199030205fc17982a716ae0d7c146817502e2172c06584f70229130651b838b1d0244fa1c5cd85227d07b60c0817f054e0bcc146835f019605d42e281730b9612dc07340b98c122f14442402181720e2c01081ed23050a8e11a868883db07948b8826703da07bc0f38a270c0a1c9415184c1038647a4266c00b1f311306302817f039e2c241f691e8854709c45f1818f25b21304266819d081e104433087750db21ebc151818102fe091c0e7823f16120af41f883ed1da2207a57cc2470301289e302826725824d4c95e827904e2426c8818e29204121861388293831e04d60ce813484cf28dc8a040b983ca00842ed838b017245dc133829322b121260e1818085271c9413884c7070a0e1c23686dd0482105c35182928e77131c69a4267946e451a09ace43030102e60f28021146e18141c580b9026a131c39d81e717524af41c38af9072a110420784170cc21dd436b86fd0f5e144c2fd81c3229e0fb41cc83e11612365429781d304cd1cee2638605227a0fb458481cf25aa11b4261c493229104d61c5802101724b040f281351e0641d221ecd2522c104d60f28a3703de44fa05cc60503ca0d8405c84c71712103c657865d1612073c0bf85f119a102e63028bc303ca28dc89f81ed03ce395c729915122f209c412282410576071c15e824910c22c2419f84bd09860fc41f4885880430e2c0f28a27087a2124960860519a64d8c09a81ef183a008483b840f0c0a182405c800b267d02e6816929f017202dc4f1865c804334941ef8a8d25a60e0c769902d214e44441f280b5072a00ec04a803500d200840ab81bf0e7504d69b18b07026a4d52583c60917ce065c0ce81af160e4b4e6928fa7191b0e7c1c14135a6c601bc20d81351a4a0e0c76991bd25a60e7c6198491191a3e9a9b1d22b26c6349420d90c299a707949269039243e34942078cd3032e19740ce81af0cc63ed41d285e8909349449178d25081e106c42490c6a5b334941ef83e3070e3b5476883f107d215dc26092d8a6c748ac820935b1a4a4d7e2079296a5b34b6429c4b07881e0dfc583535ba456002c7e15359a14e002c7ac5355a37a405c8458d25081e002c62a4cd3a39207bc85a929700163ed221ec38b144e460c1b0838b144e0794960917125ba10f49aa8b89081e334c1c2907722fe0e7c99fd005252e) (q (ReplayFast.packedGroup 6 0x1512382c2f903c5134e192816288270ecc5ac42658cca185a0d1cdfd1bfe17420c5c18b00420994382418b8042104c71d841903162c2489f418b8042036c31a860919aa00842098e3b0842036c0e481cf03aa05fc0ce81a30316134c6148db28347104c01080db034636cc8a14413882600840f88763083244fa3b1c0db07be0f9494e44138c12036c010863519aa07dc0f881e50e4a1b340d183df1aa20f84207841d082618ec3ee81cf03aa184c0bf81830aa206741578b070ec62e4c5d78bdd20312ebe37f85e69727184c3d691df1b6a3a9c71085e71102144c42c47639c821d8a583c6cd1bee42343b185e70dfe42420d1c3e51cee450c5c9914881b7068c3bf80da944f0e542fc477f836228dc0f28a268537027404b81d3845a032206dc1a3004218d472881d301b6349420c829b097b07c4584429b8c12422c8e4934b160d074e01081a31ad6036c1f68d2507c21064209852d097a07240e681cf0576364433187b10c6e18340e98183048e3a0496a917883a707240e981d1039a0fb41f0852f1a4a103c99e824d097211b436f86d70016122c181829b103e2c246cc44bd81b60fb401083e10a5e349420c8d6b034607c40fa81eb1aa218ec0e986130f5a44fc31e8413081e4cbc126838f09720f0423686d70016122c14d8d99103d036e25e80db0e0b2c2489e44bd8042036c132c1f12279068e01082650e0a068c1f6877f1a4a106420783ed1ca207946a881d5001612f485a91052071068e382802101b609949158ed51da219945f086431b66103c20c841d03462ebc90f4be19da23b540f28bd9243e106460092d297b307940cd819704be0674997933107bd1c1601080db04ca394438283ed1a4a103c5f0877f9b6645fa382ce5124563b5476891bd214e19940f886410c8636cc0e4877f08320f941f981a3039e40b4382803b17b12f861f681e503e2354484581d50016315480b4bd980d2179c05a81a11f4d12f6997843d83ca2f62132c0db1a5600847288265194207545f0843d07be106483a91731e0607946d9443d887a0fb46b5841907b645cc7648ecd097910f66b1843c97c3099465080211c4a4ccc207824d097236341f691651c96393c5f04e2583ca065c0cd819d04be4cbc1ef860f07da18fc3d591651c964cc2650c021039235441f6914e84cb00841328ca11da64ccc20c917322c20fb46d94ca1994209960108d6b1c4a07440e98ed3039a4ccc15d82c1081e104c12684b908da11c42a6852d07b636446d987b10c6e459473186df0916099440f4e258042072471281e51aa212e40cb83ed0722067499291649f1f0f642dc84fa994300840e48e251aa2131c6504ed383ca071c99b4d2b8042036c7698f8f03e207240e7817f033a062c6958d8d9b664552695c1f10392183c6c68d2a9f1f44ec769ced31f1707c44324ed39f16106476981cf02fe060c0ce82472286090412186650bce071c36886409f17349489e4ed39ad607249708d5107da0f6c74691bf097b11c425e81a29d4306c451b8e8f833206041538df3863e0a326acd33b02fd2f562db83d68757166421940db8042036c1d581cf02fe06740d88bd51ab239748d64bd597aa397489f8d63898e357a6acd14119a307c466847819ffa00ec83743ab839207940f88d51146e0f941bb8395076a45046b18d5881b700841d580db039e07440e9817f033a37cc90286651852179c3c0861307be0f843d787070e0a154420e84131cb6207a72ec1f1031937ce1b08d6b1be60f7c1f08419082614bc8aa86651c42179c3c083950f5e1c1c3828379103e12249a18e5281b7036c72e4df387ca0ddc1ca8b19091211b423783db1be6455272ec3ab004239441b080071cba075474790709cbb0d8400383ab004207246a883f31cba3a3e01d8ffe9cbb07246a88e5121360f941bb839516321224728846d08de41e41ed8df2875700841d581cf03aa39740c18247048609040e382732666103c20c900722fe399473490e322e609341c784b909be13c41d8846d0ba2122461543ab86c20eac00380db804207246a883e506ee0e5458c84890196036c0c0819d1c4245fc8718e61899611b26f9c6650bca1b3c31f43ab80420eac6f981d51cba401a1d5c0211be60d9c97081c91aa20f941f98b19091240148038dc91ad611b426384bd075537ce7288725007641dc6f78df320f235ac3328e5d0396185c30a82bd07ca0fc41f48b9316321d6c244888108da12f442c4e5d839e30a40c18db3048e071c1214e51884207dc71dd3330391376e0d8819897db002c7cf402180422fb48ac4ac783de2c22533d29d07ca2b1a4cbc5f30d8d00865338bed0042072c0e681cf03ca060c51b8247228e09c411f484b932e0662010ca670bb62fb401084670e4a376c1ef83e11096073c0e3817f033a06c471d484b8af2072430c86170aa2086c2218539081a28ec4254ddb87ca0fb494e91689a5f09c40c74cd586ca364c69c83b50b260de41bb8477093e114c2058b3f0871299e66a8a671a4a0fb41f0852d081e2fb4010869925060e541cb838f22ed299e5f68a67175647bc0108d2f158f0f8429680cd0d324b7a533ccd517da2b1c53391ee996f12e4244848294cf0aec66a8bed0042182469783e10a5a32dc53381cf030603346ed4a6794ce072265bc3e10a5a0aec5f680210c1232dc0e481cf0306) (ReplayFast.packedGroup 6 0x1c5420442d58f6e1ed43d98c4f189631340c4c729257502865ae8d830f721ed42e9862d0c56008c30487b70f5217342dd8f2905ce10e470b92d105aa066c0cb838f049a12e43e480ef0b52042c0888f07014206244c78995132625044c88415083e145c3aa86750dfe16947938b1514111d5643488590aa211c20c4c60916ba1ed43dc85d30c5618b42e685bb05ce10e470b92d105aa008c0cd824d0f9203bc08581110142360c3db87b30f521d5420a841f00ee24ec4bd898112fa25fc18982a50a2e06223aac60916ba1ed43dc85d30c5618b42e685bb05ce10e470b92d105aa008c0cd824d0f9203bc085811101421edc3d98975137a25244e082a50a2e1d543eb8123001216946f14755862a162450e81508313086c1bd885f10d221ac9a2875481430f940c480a100ea0f7a050cd830f721edc3da87a91016105420f8a8b00e60a9428b8b2f1666089c33c8869105e2164091855f01422b4c0318de290171ee43db87b50f661ea46248c43188e311422882270cf2217c434886b268a2cac15285170b120c543aacb0110b21d543c447c986ae0d2414642d585ce2d7470b87b50f72174c315862d25a217342dd84390046170c1ad8357071e0b542d28de308120edc6dc81c518aa1f2405089828b4b1ee43da85d303c218b2173c7b50f72174c31583e5171e008c3dc87b50ba618b4315838f049a0b9c0cd81970b4a00b451245a58b760d2404d811102c10b9e011824d071e1ed43dc85d30c562d742e685bb06b60d2475282d50b4a100c1db80c9013622b460e816105ce3cac088883a8b4b17342e485c307b24a5c20442d58f721ed42e9862d0c5617342e187db0b49008e3db87b9004617d4405887907960b545ae8de3001236e2405c2d516ba008c77a88b51c2e1edc3dc85f50b9a16ec2199297101522d64e392cc8fff0f941ef42d5804629ac16a80230f721edc2fa87ff10f20f2c4d792cc85ab2d7401187b90f6e17d43ff8879079626bc2e685bb08660b5462888b4935f10646d480091bb124be0fb81f11bf122d616a892f1df521e63db87b90bee17d42e685c903860f423ffc7b70f72008c2fb819d1cba008c3dc87b70bea1ffc40585cd16ba16ec21992971d2e10646fc81f7125e3144756480b8f721ed42e685c907a2100c52047ff8f72008c2e68b5d0b7610cc3da8a3d080618ac58c860310161ffc7028efb084207dc49747ff8b9a16ec21984190b760d441a48763059e1ffc3f5c7eb1c39202e2dd834900762cfc0cd8ca101391fce3dc87b30fe51c3e5ae8e7480472d740118e748b3f0dec51d888c815314b415d87428047008c20c8e58804717342e48b5d0b7610cc0118a2b07ae1c3c1b0880b0152180c2ec86990d2a13dc43c81f1180229c2054c80b03e217345ae85bb08662c442e4802314560f5c3db87b30152065c2cf8ead123a29ca054c1f703d617345ae85bb08662c44008802d005e34cc48e87b70f66028c6a089c1155e1144054480b8b9a17245ae85bb0866008c51583d700221ee43db87b50f661ea46248c43188e31144058a770cda00b4017898f148a05bc152851718a204e460f82dd06122e6c19f480b8b9a2d742dd84331015008e2e68b5d0b7610cc1ca8d630832008c45a880b925e314478c40239ac6106438783670b9a2d742dd8433162226bc2cf81970046028c5e18d3a804718243db87b3089a18e44058d4110d2144c41483af0022008a69dcf1906a20d246b549af8b9a2d742dd84331622358c20c83950e1e26bc1cf88170c722f0c48e8dbf1a6707c40d78eac97871edc3dc8d3b06c21ed42e485bb0c0618b45e185d90d321a540bc84f718f234cc35086cf1e59358e1ca870f06c217345ae85bb08661ee43db8eed1ac622d440b86391a7636343018bc30bb23bdc34a8d918dfe3be26c6c35106923bec6b5c2cb1549358e3dc87b50fba30ec2ee80a318a6314477d8729039931463dc87b50c06200261dc7dd0f721edc3d98c510c6e31625f4c60309891c3e5f485c90b9a0f3c5ae85bb086628ac2ff87b90f6a30ec1f28633039e358c20c870f1db60fbc69592971b1a0722387c5c90b9a0f3c5ae85bb08662fa451585ff135e1c3c45a4d638b9217341e78b5d0b7610cc5f48a2b0bfe3bb47678d6b116a0fbc2108d2b252e381261dc5c90b9a0f3c5ae85bb08662fa451585ff0f721ed461d8cd50c06358c94b88011b1b17242e683cf16ba16ec2198be91456170c0fb8d6b03460e5c7054d638b9a1ee43da85c3081218aa66acefb1dd20e5c78c4c3b8b9217341e78b5d0b7610cc5f48a2b0bfe1ee42e18d6319aa35ac49784211c0a4a5c20488230c6e30ea6b5c5c90b9a0f3c5ae85bb08662fa477689af145617fc387c1af0e1d33562e485cd079e2d742dd843317d228ac2ff8419072e24bc2cf81af19a9358e71f8ece97d317242e683cf16ba1ee43db87b506a20d2476f8ef51e260e5c5f48371001a378c0f092d50c5a3c9c3018f2b1d7e0b2c1628cbb0d3e32e25f4c7b90f6a0f941f7863303c2378a3f9cc030fe62fa2695c35b06ae0d441a48ddd1bb20e5c5ad4c038fba1ee43d98c030c72301266ac1970e1d26be4d787dd122528ae3dc87b314561f74618863718693286086816098ab36e478981a11d492d763dc87b316b92f86068800697bb0ab43904b93828a0bd40744b078ada0bbc0a247638ac2)))) (q (q (ReplayFast.packedGroup 6 0x19b40e689d31e3906961ca85dd034a008c4188d81089a1ea449883e50ab6205c78e8801044219e443488671de20ddc76e83a310b214d45e74867872a008c1cb89cc902f008c2e685bb0c6a219c4088433123a205a433c72506a20d245e4891d07c614b416588669263008c1ef83eb081e0e3c40848318bba1994306874d0c1620c439487270ef21c941a8834905961c9401187b70b9a170c2dd8cc11262101c43f853e90631c9401185cd0b8616ec1a883491046101c3bc887f059614fc433477990023c9a0d2c5dd0e4a0e5401187b70f6a17342e185bb138e0694332860f1a5a101c5ac87790a7e35b429b83eb1e0d1de624485cd0b86008c3da87b71a5a101c43f86a71e4e0fae3dc87b307be0f842078827262e197a0d2c7b70f6a1774499839500461ecc4e589d7034a3c8409d86971de2176437983971dba2d6423b8377251a0f946478e10834b0e542ee89d7007e272c4e382210f6e1ed43d98d79089a008c2e685c30ef21ddc33c8869034a34b42038b5910fe12243538f1e834b20c40118d810f5206943538f1f10fe3b741d183eb10b1275e01187b70f6a17342e1840b1bbe34b41f789cd86ee3b724e3c7b70f6a24cc3d98d790046271c4e589cd1e421ddc4008f1c939b1c9401186970bb2200430349cb8e4a008c3db87b50b8616ec77f853f0a6e35b24e3c6650c320f941f6837713833b7c400c801137b1ee43d981c913ae0f8a4d7c19d1989265615d81cc907f0e543db87b5107e17842ee8bde9327103c3ff45a594d23c32011c0230b4a3a22011c02303ca31424c8c19d15f1260e30085d883af260c0eb88271491260e3dc87b70f6a260c413872719be338c2ef8bb293071ed451989310bbe2f5c3948bb092631edc3da88799ada1ca466c48678f6e1ecc6b7882719c920be41387b50f6632f43938cba8b4b008c0f287b90f6a07240e681cf104e1692405cf13072e3bd23a7c6ff0dad1c561cb83828ceb065c75541f583f20632052c4211c1502861b185d8804707d405280a100460d8c2ec86031dd219d40cb81af0e1f002c6df4675804607d438783630142176430180a50cea1ee43da85cd0b860d6c1ab8ead03e207240e7863307ca10240bf8ac707be07149af8e1c8ceb288c535819d1cba3ab2336c1cd0fba0f8a2d2d29b0c6507d60fa870e85ab1ed4519863905aa308220aca3b0fd10b5631c867483eb1c941a88349059607d4405841483eb02840118b5d0d9a1ddc16a819b067224c443381f485ab1c942e185bb06ae0d2414681f5019e13ac2a2848683eb1c941a8834905961ecc2e185bb0a7e087c5288cdc814b0d5c1a488790d9a169416a825f0516065c336877703ea02941738ec0814b02843dc87b70f6a1b140528179080618ca336c34906ae21e436682d5051a16943a7802306c602842ec860306a20b2c5ae87b70f6a1ecc2e185bb1d7e0b143368ce519c61c9c66c853f0b52103c417466d858a1ecc2e185bb0dfe3c9c43f853f1e0e14dc23886cf19b90b562d288790e9e008c1b180a10bb2180c1a8834905962d743db85c30b76066c33682d51d7e20ec162853f192221fc37f8f268cdb21e42d2874f00460d8c05085d90eee19b438a45a590f21b343a7802306c602842ec860316ba1ee43db8f2b1d8e260c0cd85a51d5a07c460d8c190bbe33424c1c02306c602842ec86031d8e097c10f824483eb21e436681f490f3008c1b180a10bb2180c43c8e88916b328c1ef487980460d8c05085d90c060d441a482cb16ba202c79484159d8a0b1443c825f03363aac0f88415105d21e640582e71d89202e050802314f61ecc3db86f30972097c09d8aab05ce3ad23a7c02306c602842ec860306a20d2416587db0f6e1ecc78c874f1e2e04ec3798efd09722aaa3a7c0230fb63adc78c82c516ba3c4c3d98777184e1f74417466d8c061f740f8866c8e174ce42f5466d905e3ab2335cc3b0f721edc3d989dc883b07c40c841f580460d8c05085d90c061f6c0fa802306c602842ec86030f721ed420e8f310dfe30ec1ef86d907ca18cc0e781c90c7217941ca8376883b1ee43da880b1b0e20bc3ee8c3b083a07343858709058619ac394863718a519ae3d480a3003e19b4335874f0ea2207a417c7b90f6a0f7c1f183e5104e4cec319480b8dfe1ddc36c41f58f5235fc78b8f190eee028c00f874f0ea21b6436f87030e0212e45cf83df07c622e4224853503ea07ac40f4801904e072a3aac6ef0f9102863da87b90ba618ac05087550fba1ffa3aac7b50f72174c40047158fb61edc3d98c5901460d6c1ab85df0bba2e5c5e28c348ceb1ca462645a59d5a3cc41388ec68b3f0b243a1441f983e10563dc87b3184e18dc61142e7858a0912050cb5d0046028412f819b05ab3a9412f87b70f664a544f284f50df102860118b5d0c121ee43db85c30b760284366813b0d2a1a3c7838f2b0a7e3afc793853705aa0b9c20a8313083e06242388d670b0211442cf92e8883f0c4c36687b90f6a32ac6b486ef08a2355c1bd858110be4d1497444158f6e1ecc00f8d6f0d420902173cb5d0046028409d8f070d2a3cac29b85c30b7614fc3dc87b50ba618b431587b30b9a10544e682e70671105601187b50f72174c315862d01422d7409d8f070d2a3cac29b84151d7e1ca412244158b8604ec2dd86950a7e1ed42e689cb19560b9e51280610dde) (q (ReplayFast.packedGroup 6 0x884165c7b90f6a202a110c83107b60e020d2c7b90f6e1ed46748ced19d619d435085df17e606946314189834620342e485cd0bb620fc1e7802307363c7c0d187b70f6a1ecc2dd84b903120d9416586f31e421bfc6858d090bb2088479185eb0c0a20440ce843312250b2e01187b706a20d2434b86991e423c8c1658eb90dfe0b1465c41898972008c76e8f1f0f6e1ed43d985c90b863bfc55184b709261bcc34a8eb919ee33ec67c81891e4520fe01181a30f6e1ecc75c880d097220fc55186f30d2a1be4791825f05cd20fe2e185bb094e033442a480d80460e14778439b80460e6c778883f10fe21b445a80230f6e1ecc25c880d154522d6011887f1dfe1edc3da8c2d06e611c436185370d223c8a436c39b107e21fc5ac848900463bfc5348aa308d920fe1cd81a30bb617342e483cf143227f401185c90b8616ec347869109ee2a8c791853f13e9202e30786111a0919d63dc87b519d21834676439b83460e6c4fe87b90f6a1ecc2e485bb06a20d242e9868f0d221a4c27b82cb0cea196432d840f03ca0f7c1f181cd0c1e18444138a6f1ab919d62e185bb0a7e176c01185cd08662a4433a86650832354c5528a6e8ceb16ec2e484f70ce90e6e0d187b90f6617342e485c30b760d441a4839b0ba61a3c348869309ee14fc16581c903ca196c21986070ceb294c4368f2a873728643db87b50d8612240d187b90f6619d440081c9039626f40f282bb0a5a197c3a1840f1df60f7c1c0844d073629ba33ac7b70f6a1b0c24481a30b9a16ec21986070cea3b7c377c3ed06e119d63db87b513d1181e2ed85cd0b9207240f281d107ae28aa0e8c02306b60d440f28c0303c6300494b892e834b05e45db41a38f721ecc0d281d10316068c2e685bb0866181c0d2866b03ca008c3dc87b70f6a19d440886651ae636cc30881c88ceb11dc33546078b9a062c2dd8433034a0e542ed80230b863bd44058f1d1dbe0e7c6dc837707ca102c30380211e51181e3db87b306b60d2434a86f5191e385c94b80b5041a064c01a41a5831606941ca86070f721ecc1ef840f100a197c0f2821f0399062e1ca81a503162054303c0231e460f941bb844c8317062c289c7b90f660746302865b2586103c23b418b8316144c78381d1072a0e3c20783910972349445a8ede8a2707440d183950cca2f249c785e703ca06740cb81f11c89062e0e881a3072a144c010866517924e3c2f381e5033a065c692818a8a271a642ee813b03a2144c3328f288bbb0d8c978451383a20d8c34c813b03460e542f385d9033a18147948bc9271e07940f8867483a30e541c7840f03a211de0f287b50f66073405483e2874f09cc36e41d1804607441ca839109721ed43d9819b04be3ae41d38eff048a0aec67e43a786ae0d2409d84eb0519074601181d083470694011847703463c8c0e8cc1d1d3d068e23b81a30bba028c0e8857b034a0e542ed87a906b60d5c3038d891d5a144c0e28dbf107e15441d345138a262052303c52d0b671ed43d992890e85144e1f287c308990e9e28985e3074e21640c6818f111e0c4c498447788ee068c1ca838f081e074429681a50b6607943da87b30c0e26543a14607872a181a2d9c1a3072a0e3c2e685bb0dde16cc21c46ef834611dc1ca838f081e06943dc87b30cb61814303cdbf074a0f7c5858ee88b67068c0cd8395071e103c1c881a5085e181c37787c9027616ca377c4eb0b65181e1b180230f523c8c6c486071e56176471d86ef17b23cc2498c6d10f0d219e34a84fa88ef0e540d183630046205c0d7817f0302034c4ce41a38f6e1ecc0d184770d2a1bd43da81d10a5a1d0c1a8930a8bff07dc62145a5967e385a23bc1a30bb606941ca80230f6e1ecc2e685c319aa3bec1b08b5909120ddc1f2840b0b4a1a5c2ec86f308ee323c9468e1c8b4b3bec78683df06fe11b21cdc87f0b49068e2ee80a3034a0e542ed81a319aa3cc45ac86ff0d9e1224797887f08da3c320d1c1d10a5a177405187b90f6a1ecc3a182bb0346174c2eb86910bfe219c1cd92c913261962433c6ff0da2091476045ff9b223bda0d1c7b503a214b43d987430576177405187b70e7e18141cd86ff0da2068c77b86c5048e08fc75841a38c0a0e6c1cf83970bba028c36785cd0b7610cc3da81d10a5a1ecc3a182bb072a176c2e485c31262219c43d81cb039a0ddc0ea81e50bfe068c94b8d2a9263008c2e685c307ca102c43d83df039a10640f28e17252e36e21cdc5cd0b7610cc2ee80a303a215ec28981a50f721ed43d48d871df23ca4955839b1a7a154432188590626223c3c34817835e00da2d9c7b50f66170c2dd83510a824c2c3a141d183a20e545e780231de24a6c43341d18bba028c28983950bb61ee43da87a90b9a17242e185bb06b60d5c1a883491262184c30a83e5088e0ddc40b81d103aa0fb41f88b5b07c6103c2c285b3136e0e3c2ff8ecf00224acc05981a3016a2742498c39507c20f94308837710630fb40e483e3137a1f7476f444d87da3ba20d2c44d034a028c39387250b8616ec1a883490a8a0b3c519481787da35f2336c2230b6514d639287b90f6a0d441a48a35059a35a44138cde889b1ed43dc81a50e4a0d441a4844d059e337a226c7b50f7206943928827146a35a20c4c72900461edc3da818904863c7c123868f0d890886393872900461ee43d9891d081e) (ReplayFast.packedGroup 6 0xb560ce85ea842717ac65486dc83d714dc0eb41a3804602a40d187db07d607ac31a85cd0b86008c05481a30fb6101c1ad87250b760d2423587770bfe084c549813b0a7e14d429b820d02720b52109c5ff03d617342e180230152068c3ed84070e4a16ec10985450fa1084e2ff81eb0b9a170c01180a903461f6c203846b0efa1dec31a87b90f6e17d43da87a906b60d2429887271a5234b431c86670c6e30f4689821301260e240378b671a3e05a40a985090cd91f4623586350f720d6c1a48d210c72083461c45ff94d6068a235c39b104507ae23580a903461f6c3dc87b70bea0f0453585ff0fa21f740f587df0e9a002c6dd47df8b9a170c01180a903461f6c20383ed10461b343dc87b70bea0e541e087b506ae0d2469686d10d9e327c68f829100160dc42758dbb092636aa0f5c7b70f72068c2fb819d0bea02a43ed87b50f663b84748874d003e06340f2818f0cbe1b5436881ea8fbb17fc0d1846b0b9a170c01180a90fb6101c3dc87b70bee1c943da85c90b761f747718ee102761d3429f84b71dae14dc6918d691ada353430786a3181605e464147dd88d617fc1f6800b0b9a170c01180a903461f6c20387b90f6e17d41e087250f6a16ec6de8dbb02761d3429f8dab0a6e348a3e8cedf001636e22ffc46b143202a40d18a6b149a29e42e685c300461f6c20387250f6a16ec29f85ff0a6e14d4785882310de1c9c64f45ff8152068c5358a4d14f217342e180230fb6101c3e885ff10760fb45498e9104e23aba3e8c725027111ae0d180a90fb6008c1f5c7b90f6e17d41e08aa883d70e246b041d788d60f720d1ce6903d614b441381a30e4a02a41ad83570fa207340e581e5039e04e40eb882f033a0edc2f481c50306066c123825f047e181c3078e2107d63afa3e8c5cd0b86008c20381eb0a5a209c39281390ffa1fe4736453580463bfc1f68ed683d71c942e185bb0a8a07ac1f0446b881e2b2c12641eb9cd21c940f581391466181c33283ed0c1e27020f5c3e107ca4a741f28cc703d60d6c1ab8351069222120f5c0a917a611aa0e8c1cb0c221cc2054c0a91cd21f443dc87b70bee06740e881e5031907463ee85bb0fa222b42e681d10c6a10cc10f81ea83a31ee43d981d1081e197c73a41d18f721edc2fa8395004614d40e883831de114d63ee87b90f6e17d41ca83831df507463e888ad0f6a0f7c1f183e50736209c39381cb03a214d23eecc1d0fa31f440548e688fa329ac72247cd8f721ed462383df0c16310a3bcc6950bb91afe27584868ceb033496f4607804639b22ffc7b51046348c39487fc8bbf18dc1ef44778f6e1ed4696860d17f911361f783de883f058404b439b8146182c00f43818b760d240b042218e4e2d4a0f5c9ab083d0746307860d1985069601187b90f6a17342dd835b069210e41088e110cd619940518d3d188624740f5892f0ffe343c1f483f107e618443f981d1018e26ec05787cd032e27bc0bc8c790d420b8c3ad41899e5204ec78340a98346176c3dc87b30b9a17240d280a90736062423b86590c0a0e041f28377089a0f5c11085a51c3908863dc87b30cbe0d6c1a482210415169620d83828443088440043818f661ee432c86050cbe07942d28c8f070238722d2c7b30f721964302865f03ca081c1c08b091d5911de0c481a3081e0e0a226c03b06c217342e48b1906ee0f5c05a936100cd06260d2839b015206242ed85cd0b9216ec2d283e506ee0f5c226840f086a00ec23b80b51df601a40e78800889b1ee43d986590c0a113477d45a581521ee43d98b8f0cb218141f58efa88ef1ee43d98476873702a40d281890736103c1ef87b90f660fcc2268de708ef181423b865a8737008c3dc87b30cbe19640f2860507361f7c226cc2910010e6e5ab8de707030f8441381cc815302a40c481a3004617342e185bb08660e04205839b0bbe0fcc6ec439b86b60d4401181e30bb61ee42e685c9073610643e882cb089a0f5a1cdc35b06a2008c0f187b70f6a1ea46f187e51b060f7c0ea88230822105c5ff85a517f90e062e685bb086602a40d281890346176c3dc85c907020f5c1bb83e507360b2c73a45a58e9a1d5c37f8709176a1e0a1cdc0230f721ed45438ef51a0a0e6c678438180461ee41ad834907020f942d28a871dea181c7028211084217fa303c35b069200ec05a929700ce08340d78607167d16961f2835b069211341c1841b1c2e00ec05a929700ce08340d785a50c0f035c0c0444d8f721ed422645df80461ee43da8a871dea34a4687839b8e9a1f746d9880487030d6c1a483811dea0f7c2108e05252e0834110860687030d6c1a48e3f07be106c70b929703ca08340e48221839e07b2054c39b0442176c2e685c907020f5c1cd8ef7034a06243dc87b50b760f941f98de5015210cc793844d8cca106469e861103a24e3a054cef70f6a1ecc31a92dd1c3200ec05a8069039e1de40e589bd01523cba1c0c39b034a2c2c110c2211ded0b2e332841919e108863dc87b307be103c20c8f2707d619643028f2e834b06241cd81a30bb6008c3dc87b70b9a17242e18407079e088425c81a51dc20fb4674882319d619943678f271e5a2e3c35f41a58b9a170c01184070b92176c1e781a505961ed43d988310a5a072c15d88270e861132110c1a3031217342e18023080e17242ed83cf073639ec0d283ed1d9e))) (q (ReplayFast.packedGroup 6 0x144c71a85cd0b760d6c1a48189007637b421c8211084207dc61b401f8f6e1ed405180af0a7e02cc6b0801f061a052200fc0a301661edc3da814d170e02a4077853f015e35841ad83510046181c00f87b91ae6183c60881e3054217741a4803b00a6062c10889d51c2e01c462b40b38a7e02bc303801f07da0f9405180ef01520d8c01187b90f6e0d6c1a8860b0c22356c60682a103c617742ec80b30f863b7c0c5830d251902ce05480ef0a7e1edc05180af0f72007c303860b1ab60d6c1a880230c2230340f182a10bba0fb42e4835725f602cc09c8da11b72062c1868b3e827305b407787b701461ee400f86070c160fc41f4839b03461ea408f814d170203c409c8cad0d9a1f2209cc589062a296a059c7b90f6e1ed4562860b159102be303801f073602bc36a86cd014603bc3db87b506ae0d24059860b051a32c2059c607003e0e6c05786d50d9a028c07787b90f6e0d5c1a4828d195902be25c801f07ca028c0778607034602a43dc87b70b920d5c057850b097e02cc09d8a931e621f6c3e183811e2e4bec3328ac481673c341db8f0a815f068c25c80b301520934303801f073616041f883f307d2028c3db87b50f5217342dd885910a6223c5ce87830f0e18d41988315062610e403780af0272182c62b808b13a904e63dc87b7170202244e740b39b120edc6c3401f816602a400f8381172204e21dbc7b70f6629821c0c0a908ce1a642ee86728273007c73a80ef0166008c2e685c30272101c1c080a301521edc2e485bb06ae0d243bc84fb051a0e445bb8ca7076e03c497d8aba803f04e420f801f07bd107e2e685c3004604e4203840b0166062c59f80ef0702028c3dc87b717020c3405180ef01521ee43db85c906ae0e446ad83b701e64bec562430d8f6a1ecc2e185bb06a20d242cf847d0b650a862e485bb0d32219a0c5c635014617342dd835b069210e4108866a814b10843ff401f81de17342e18023080e02a4051840f0fb6102c30385bb0692199431b80a5003e00ec3068803083d04e605186070f721edc2358d270272344431b80b302724b1473a41398f6e028c07785c906ae02a409c87c325f62a741bb85bb06920e2468e80f302c22d9209cc0a30f721edc6938607016611ac09c85df0c0e02a476f80210ef23b8a09cc60701461ee43db8d27016611ac054821f027217d4675818b0a263c4a10fc6371a4904e630387b90f6e349c0058139081e349209cc60701524b146dc83c1061902ce05185cd0b86008c10f84070e1a181c3dc87b71a4e11dc0d18ee90f6a34b423580a91b120d6c1a881e3007e04e466082dd061202cc78c83c10e1d02ce3db85cd0b86008c20387b91a4e181c23581a30f5217242ed86650ce219bc1ec80110eaa22344488b9d160202cc4d9802d00562f1c1508a9c8eab1e242c28d248e1b068c05487b90f6e17d4675818b1e31087e054881501520edc09c80ef0b920d5c97d80ef0b760d240b081a301461edc763821f169e09140788a808cdb17342dd8b3f0a2610e2051c0a30cd9069606683510b861ed43d985bb0692167a051c0a30a7e06263da87b325121d0c2968607042e0f82051c1a30146144c74440a38076181c05481a50e1a028c0c4470d834a16ec3da87b30b860d441a484670b3d06962e685bb0872068c3f540a3983a00ec1ad8349042217342dd84390146181c38681a5089e18e43e641a5834a37e45358e0a8e1b10846fa46738c0e02a40c4c021031119b629f80a906c61ed43d985c30b764a243a192f50a81167e2a0859e8a7f068c7444531816a00ca1f5c0230b9a170c2058b3f080d053607783808297133c0824149a6fe02a2051c0ef0b760d2405181610291028e2e685c30046181c2358407081600fc051801f0c1a068c05483630f660d6c1ab835106924ca41db8b5901aa037c070814b05d2157c05384cf11021d6c3508a2f17d5052e5178af48293008c2e685c30c0e11ac205803f0146007c30681a30f661ea4298814d142627cc51c816905d2157c05380610fd2133c971894d173a2204113845110321d6c0a4814b067e1c3440e414d8a62008c2e685c30c0e11ac205803f080e028c00f860d03461ecc3d4816d054a145c0a683eb0292052c29f85ff05d2157c05384cf25c60cfc339881c8bff2bd403089668a7f181c1cd853580e60f7a1f5c367007e2c94575806105d2157c4c080a70f8a133c5b0888106e61d6c34f8b74829b14c401185cd0b86181c235840b007e028c00f860d0f6605345928aeb00c20ba42af89810673029c40c8b9d0fd1053628b82a502da17342e180230c0e11ac205803f0146007c07787a901e203cc19c853500c20fac113845110321f3c5ce936d029a1b7c388414d8eb21d5c3e0814d10a50fae28b82a50b9a170c011860708d6102c01f801f01521ecc4e489670eaa0ba42af80a70f921f9c366813b26da1c441f5869f08d914d62e685c30046181c235840b007e028c00f860d034602a41b187b315ea0ba42af80a70fd2133c5ce888110321d6c4c5869f0d4201546038a1f17d514c62e685c30046181c235840706ce102c01f80a3003e183407780a90f6e1ed43d9805900c6017c5928a39131603c407987c5067230245fa875507120dcc3618c05012e301c039869f1c310fae05485cd0b86008c303846b080e1f6c05181a31e1a3bf42ee86651e0d) (q (ReplayFast.packedGroup 6 0x2e0c3b988df02ea1dd40b981e50c820cc473841e9881e05c42e785c506b207a43448e7116f20f6c2108b631be21116205803b123907a63a58743081e05c42e5835502ee1e343028e7f0e8e1a44723871f03d237c404d864d040e39044eb8271168107a60b8867b1af605dc22281e912de2d3403a864d164d11160bb817112f22de432687d283d30ba42af817102ce05d42bc81e913a61114511864d13f228645984a2385d2157c0b8816702ea28345c08a198a2e2074509d2e30209274e0bb817112d619344bd41e985d205dc0b8816702ea0c1403a897d12760a9409b84cf03d119ee0b8817302ee173c1ac8ad715c6230c4a7867b15ca1a241ab8ae90e563a143a1864d0c96284a33dc17102e639ac2e785c50cf639c44e98ae90c16183456d8ad10816016c1ef840f084224746f849d382e205cc735867b1ce2230c1a785c50ee21dcc4e98aeb13fb18e431b8e3a8cf705cc0b889fd0cf62ba2509cad301362b74504c0751be119ee2e2834f0ee218143b9817302e2230c0ba8331866219ea4fec66302e205cc5718ad71cd6172c1aa874b0e5618347428ad10e861e3430287471cfe1a4438f8e7915ce1a8437f8ad513eb28b4732467b8cf603b24f9c32f0ee61d1a4f4c5cf06b2192c34449e58c7207324e4c34f0b8a18143ed4357869e17141ab46e58b9616f41aa83470dca272438f49dd8b9616f41a386e713924bb24ebc355068e0a2a326c5cf06b2193434449d38b7a0d1c39b832f139121464288843908613520aac0f1053234fc0aa49d19b960fcc73549cf96b20e546a947f3937a1fca4e6c16b02de05a44a7802b15b1272e2c584f893931e8c72487a6938f08cc06449c1850e1d624dec39108aa09324ddc6950c061d224dbc6030d221d843a349b38ac6102a2ddc1e110da100c31785bb0c6126ae2ce87a2933b124c64b47c58ac62d6422d87c48c1f0c5c0c1860f0301265624d8b5893170ed42fc494da5960dda499c17702e6019a498c78d0cb124be12382bb048524760bb8171012d1f1e0b88175019e1f1a489c7170d8922d63a68618915b05c40ba81151c3d22061d283971b49022e22c808a90ff0abc153819890df174c17982f70c6121b60f0818290cf0f041c74859806200dc23185fc90a70a9c0c04501844e114420644fd8a0216dc27e483f86ca0d8c2c984350b8e13da41dc36308aa10d2418c3610ade1d84203482f8b3a0592413c5210a320e42411c5b50b8210e2410c1df03b602ba0ecc1d903ba02ba40cc3230b2a1bc43d347c1883e09321aec2f706b90e2610180950642066a1bcc36307121f041bb856906f10ede126865d0cbe18141db48178efa4d04345468d8d1a4d044f14811871e093428d83d8901b08bc2cf877d071d04c609886ca90170a040cd4801899211b21eac1af03da30046198181040a200400f40c38362200c1ea80c308c617e2402c1b1100605fc1ea81d90bf2118c0634803835e28dc0c081ed03320c7c153801e90031fe43fec2ab03311fe601883f7102d1fce1ec83908fcb1f94210841b23f91fae64d82a700451f9e129817c8fcb427c20c90988fbf06c41568198811708b404580c48fbb149c29183788fb71d0c3a486910ee51f462cc87cf86461e8a3e6c6590cc21f2611789e28f8b162c059851b0a320de23e0c13b0b260de428c80b28293162c0a447b988be03223dbc2ab05111ed629b846e8f67060c157817e8f53094c3c4c1bf03011df6230868a8ef706bc3874759840e066a3abd1f9073247aa3aac25725b51c3e0bf82f303011c3627a81168db7114c21c46d58dea1bec28e87228da716643d246b78a6e0f8a339c2fb015d052628d81488cdb10841f1466b97ba1b8c2ec460f85520bb2088c3210222165c0b246078b36167433042ed84620bb405745dd836217ea2e8c1b102fd17360bb8175035e00c22e4c4c9070d170e1c28e548b770bdc311835d163116ce316862f05ee15bc3b7459f88ae193c117868a8a7f165c9c145138f1a1bca287c65b0cc22f940cb44bf870a1b4c0c7447d8dd24bb223bc51d0e4111ae06784ed0d2e120a227c2b710410ede2ca83b6883f026c1f5c59702220c840b043b786461bc43d1439b85f618a43b84381847603221afc1a10bd50d6e28d8529022d0d5e3b88605098a1dca1a8c4f504990d26295872286631adc17b85d90c0a1dc2186c40306ed0b4e33f82d1064e1962168c67f0cb90a862df813f0946087607580e705624bea013c67f0c5d007e00f8026842f007c93c41a5803e4c420d1c01f0db5062e00f8d028313007c983414d803e3aea0a4c01f0a1d04ee00f821c8273007c58b40b3803e1742057c01f06bd02a6168834105a502966128c270e4e3082051c5e91926185a011c1af0331007e29f81a50c0e02a41b18007003e00ec10b80a906c60694003801f0a260d6c1a880230076078c30380a308d61ee46e78e7503aa177c5fd401f8a2602a400f85cd0b7610e42d483490f6a1ecc2e183510b3d028e00f81a5014a0fac05485cd0c0e16ec21c80a3049a16a427a80db1c3502962e685c30046101c205866d2589028e05485cd0c0e16ec21c80a5049a16a427a80db1e51007e0d2801f0292144c71a80af01460fac0528dec815f007c2898e350c0e02a41ad834907e60fb46e38e2d00761f6c3368ded042238c42108665089d028e00f81a50292) (ReplayFast.packedGroup 6 0xb1e0bb89a502ab0b14723413387c2072c03a857d0e4a088401f821f02e6172c2de835502ee0d1c0ba8307026624e42a982db014e1f8c50e92f3108e054c0a882c70a720ce407784671ce227243c68e7f09f60a349c54133869e0d6410f817306aa05dc2e785c5068e101c1ab8155026615442a6852f12ca257444284a50ee5055615e8e4682670d5c03a83070afa1c94110821f02e60d540bb834702aa04cc29c80ef01e603c4427884d12be254c111888f051a054c36686f106721e0c2ff415580ea0c1c10f81731cd635ec2de817702ce173c1ac834708ce0cc450e84450d1239c44b183390bbe199c334815512ce206c4a987a70a161bc44af44459cd6105631a830386062722198c21f02e601d42e585bd02ee054c0a8833901de03cc738833112bd0d5e03a83070afa1c94110803f043e172c2de835502ee0d1c2a982db014e1f8c50e884702a6054429c833901de03cc07884671ce227243c684fb051a266a198c9c90f1a13ea110c21f1cd605dc1a785cf0b8a0d646e581e303aa102c4e88986843f01d410f83e502ee05cc4e8806d039e019c01d8df100e2072210fc1731cd601d40bb8221039e07546e5821f00c9088603a85cf0b8a08842058535082a37c214ac1c302fd08860b98075069e0d6411081e315e22fe45f785530afa0c1c16d853502a6284c3f742219266087e01d85351be104160bb834f0b8a1c943958771136901d6082821f044201d473582950c6a0c0e3c680211cfd0a5639a87370b8a0d3c3b986631cd616f40bb81730b9e0d1c73887a70cca399438b85f506060a540e781d51b961314418806c860739ac1f68bad1c990a5673885cf06720d5c6f8803b123a2e241da83aa820b19ec19882db00ea39ac0828e71052a0c0c30583391be20d5c20ac03b171e24721abc171069e173c2e283590816078c58f433988420f7a181c5bd02ee05c41a785cf06b22df44bf8b230aa6078c01f833900de108421c8b70852b0b6c0bb817106b20d1c30681c703aa2df44bf8b330aa60ce40378210826f0a9428b8294820b19ec19882db043e1dd4110807502e239ac6bd85cb06aa059c0ba86350f1a181473f87470d321a4438f8e79020a399437f86710cde2dec50785530db21d3c18182990aee142c40f41059cf20b6c331817702e2176c2fb85f506ae04dc5bd897d0aa6140420a810486af391c12381b11b2a390209bc17702e20d5c5be897f0a0221a4267813686af172c0b885c50c161a8434f8b3b26562cf2198c21f044201d433181711cd6172c1aa83310f1a181473f835716a21d1c306869116361c7c73c8b4f0d421bfc4fa8b3686af0cc40b888d506ad0cc633d81711696154c0bb896f11aa087c11080751cd616f42e785c5068e39c43d383310e6e2d44174860b168e0f7c2058421007e0ce2198c695069e17144f9421f844201d40b8834f0b8a27243ed87431ce20cc45a98639043e2c9a198c1711cd601d411089c91ce21994732834f0cf605dc1ac834705b60cc42a9844513021254108806f067200fc02181e3164912560b88b3503e228dc72044459cd627f4738421f9ce20d641a38211043e247401d89d10bbd087e7358e710cca39942e2834f0ee616f42e78433043e0ed424a421f9cd6087c72643319cd639c40b889fd16fd08860b885bd068e3a1419884450f4a0884395872916fd08861108b4a888b05c47428e6b06621d3473c85bd068e11143268b4b11aa2c9c393864716a519362de8171068e1cac39488dd165a2dfc323c7a30ca60cba222c1711d0a39ac198874d1cf216f40bb83470c8e1cac39488dd12f22dfc18287a3088a2daa323c1711d0a39ac198874d1cf216f40bb8347169623544b78727060a2d4c5a487a3088b1944197433182e239ac74285c5069e1dc403a867b1af62df45a885530e5a0b6c5c58331058611122bcc537110911160b8817712fe089c0b3833f099e029c02180450c310cc60ba81711422238414c82a5168627745c3430583ca05dc0b8840f0fa507a604d8df080eb05c40bb834f0b9e17141ac80750ee23a140f48689060a2df45a8897f0e5a2e2c326864b11a61f4c599430586b2173c0b885c5069e01d43b88e8503d21a2473585bd068e1d3473c833116962354393830516a50cc62de8171068e1cac39488dd16fe0c163d18647065d07a65a68b790e562e0a03ac17100ea07a4182864d16da195c2bc430583d201d40b88305165627a4597430583d201d433d817102e60d3c2e28175088a181418288d311be2e0c198877291a705c432588d906ae2dc2182c6050f1a05c46bd85cb06aa05dc0b381750e96157c17487470d221c7c469864b169228144ba830516dd234e174855f02ee05c40b38175141a2d344bd8b81060b0c1410c82a50297052c19f444580ea05c42de8177069e173c1ac8689169a2db422284388af339c43ba863e83d301d40b885bd02ee0d3c2e7835913921a245a68b6d087207a45978445812a071c01d81e3164107a60bb817301220f7c1f2806713a101d60b885cf0b8a0d641a3840f03d201d44e486891ce22de45c2863d165e0f6c108844516c501d6207817702e2173c1ac85790d12193404d8df111a625fc03a8b3291a705dc0b8834f0b8a1dcc4698075112e0d5a469c8d31c9115e6207817702e225ec5c187370af22cbc3e9c09b141115e62e2834f02e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b203ac5cb0b7a13ec2e58173001e010c4db80471b9617140ba8075096e2e3203ac17702e6100c0f0806c808f003c02189b71cf20d541a785cf0b8a0d641a3803f008e0294204836100ea1a6434a88851cfe041467785cf0b8a10241ca8136820b05c40ba8154814b05c40078043136e0d541a78359068e05d408280a50d321a544428e7f0232331c23681558972132c3df8e1e826f04dc73283b50b8504de37f82128233003472641059cf2172c2e2836106ca393425b83ef009a2452052c04300eb003c30187470e92180c643404d86aa0d3c1ac83470912124c9508884808f011c1ef81711c82003c02189b71cf2180c0bb8359068e103c02681cf00ea39940528e7f13761e34738820d084207a2052c17702ea1bfc05286630bca179c1ca819d034200e46cb40a58c5a1d2c63d8d3480eb103c3018359068e01d4106820b0cfe19643168735023e176203ac40f02ee05c404d82d11be21084738404d881e05dc0b88ce1039237c40f2809a808f390400780430c060f941f78e4d06c2011c026840f06ee0ed472a84191ce219fc2ec862b0e6a1962026c3e506ee0e541da804c808f05c41f78e4d07ca05dc02381cf19c207241bb8df103ca07c41ca809b1ce2103c217804d87063952023c173001e010c1f78e4d07ca180c0bb85cf06b218bc345804d07b601d402387d480eb05dc0b98989008a2bca026c17107ca05dc03a8df1009a07240f2809b085e253472a404d82ee05cc023804d12aa256c0e3864f12a101d60f7807d008e3382021c00f0b7a0d1c17281370c0201d408280a50232010a052c2e500ea04dc742800f0b9616f41aa834f0b8a0d1c3b78e79014a39fc3d1871f02a6399437f88791add054e300821e820b05dc0b8800311ba23b4451809502a5029609b86cd1cf20d3c2e2876f00ea3a14172800f0c0218d46bd85cb06aa029415f81050cb6086433f872302aa05c40b38175169629fc66d8cdd19b20c542c4875125d20a9413142bf8eea391c1628732814b05546104075869e171403a876f0149046619787a2814b05c474282c7001e04dc30085bd02ee0d1c0ba80a5020a1e8c72382c512de176437586ed0232268c4cc80f71c3d029609b82e51d0a16f41aa834f06b20d1c05287a3057e003c1638982857f1a5c2bc415380e237c2052c635014a39e400786011af6172c1aa830502a61c8c10fc67f0cb5054e10c817102ce05d418182c3057e1cac5668b8b1af215f4038821f02a50c0e10c817102ce05d45a98a8519ce33942be80710622054c3a8821f854a34fa052c1711cf2172c1aa87750e5a15ec39380a516a20c4c03881530fe2223c97486cd0e3e087a09bc2e51d0a16f41a785c5068e1e9408280430ede04dc1818357014a1cb418243579ce216f41aa817702e20d3c2e78359068e07dc6f8809b0866025429b8001110a1a5c2748486860739c473f877706060c16052872b18b50c0e0b88e710b7a0d540bb834f0b9e0d641a381f703e237c4720809b0866066c29b88850f8e0a3209bce71026e39fc3bb8c4f060a0f8a09bce791ce235ec2e5835502ce173c1ac81750d9a391c16280a514fe336c66e8313043218e40f8875119ae390434585db032e04dc16f8cd8843f05cc7388d7b001e18240b3817519b62bfc5418ce30aa61bfc28b8e65043e19fc66f42e583ca3a147238221858a073208fc17702e20882021c10502e23a14007860902ea1a7403a83030d1e391c73f82c5169629fc66e8043062a16243bb8cd708a2047c42f8a1d02a203c4122411f844e19e2021c17315fa003c304804317e218943138cdb197e029e2af82e9008a029a021c17315fa003c304811f05ca010c3118cdb0abe029e3af87bd014d0c0e03a800f020a0d5c48183030bb2187430f811f17e10d5e0aa8e848663186c2ec4303801e337466b89030bb218044f28e70858f0d541a78359068e0d942bc42218006025a10fc22708a221d2099c7770dbd01d67428355069e0d641a38074823f073c0bb817300da372c023804315f5041608282c71d090416742835502ee0d3c2e28359068e133c3b780758a6e0484442400f82e605dc1a785c5043e088400781cf00da111403a8173001e073c11081770ffe01b203ac1730442003c0e781771cd6019401d8df108420c0c738400f844200fc10f807502e639ac6bd817702ce05d408283e5126600ec6f883e907e20fb4726800f12c2252c4d2833105b60c1c09980a713721f8c97185870836287440e8e5502a21f0c08f8d96801f04141f2834f06b239ac110893307da393458c8003043e16f41aa81770b8a0d1c1ed800f0e4a14dc3b88885099e12943d287a31cf212543a685d90ca226fa007c173044204141ed8e6b07da0fc41f4803f043e01d46bd817702ea3a14099895b1292003c4d04133820a39ac11083e5126600ec2de85cf082a10e2007c3070afa0b6c053885b0fc61fa450e8151023e003a082c21f02e605dc0ba8133133e251c4d8810512b20d5c7424133869e087c0bb85c5026611163b88e8506621114267c4cf0e561c9c4d444cf934e1cb44ec4445899e0cc474285c5069e1dc410f8e6b0b7a0d1c3d184950889133e2e785c506c2101a24ac1770d1e1252222c21f1cd605dc22284959cf21d340aa89a6888b0d541a785cf0b8a0d641a384070a6e221425286c30dca11fa198ce85043e) (q (ReplayFast.packedGroup 6 0x135a4f2c2c5048527765e98aaa93b3001405249d7a1da1e0c29b92be93a7174c05180050e9e260c39b81f1039a114616290ec859b0d1c2e2834f059a11424e1c5b3030526061398980934f03348c4499f819a460a4bac0cd230d19ee066867a9123032c82d47e18fc222424a4c0cb21d520ce37e8bf68447032c7b340a3934e028c304800106ce088c4cf819d0362088c0f583ed0cde1ec4419800b1f0223842498f8325aa2efc0e787511f0d20ce1f68fd71c411ec60058f7c8cdf002c7ba4223a276088c247c0d3091b002c7b9422387da088c8a388e1092645245df92d5229a122e0e7875084470fb44708493229225d48a141eb8b9a270a07dc68f01f5075e111889081f71c5c36340a38196028c4d383ed01f6124c87481eb03ae14dc87641eb977e439c24692b681f725244d340a39312269c1f680a303d6457a051c9a707da0df425e894700162384247849309160db44e981d7158e0f7c299846901461ec43378425106a20cc50b881b02d203ea4e9c00513a60fa45df91a293a746340698f8093a3124c73049c98e2e1bca33dc0cb2251034e0e1818101a619ea4e1c77b180206bc0f68199030208a418f887f015d26fe217886693730b148a649878362261a4dac45b102126c643f801e93570c8c14448ad8dee1bcc456824c934f03344d3899b933606bc4d4c00b1ef5269e4179153134b262442747a78e7e0c7618e87a6933706040bf8199032e261c43f831f1335268e2178207076e1d624d0c2590305267e0c0817f0e1e06640cb887f0452078c18f8b8903b1266e759801e9333067437e85e6931309bc14946c38d921b0c1598476930f06044698198930343ac137914a92fb09cc17349758cca4b540e78616929710844a5496587220c1437b4963885a10a4059495989de10b4126495589de254e215824c929b0bec3a0494b83f24e3a4a4c3ed11c1251e23380da926302d4033441f872610bc1038759179a107c48ac02d071d23865c8846c877f0efc1c848df863e082a46ac6ff09960e9a469c25f1c8522b619186d2826709cc099488f89ba0e42442c5410e91220e06590da90f30ab439148758636058242ec3e514d9216e06580cd21e51ab63a586ac90a7032c86c484f819a4502426c0cd22c511f61f683e11a6e11a423e4847900e07ea417c0cd105d20c6066917e905f032c87048238b360582407c40f126920163c687489007032c88047c58f8a1bea3fcc2070a1d1fc601883f7006d1fbe3f088828fd303348f446bb83de1aea3f3c1f703990e1e21183868fc71bf42f547dd83ca350a3ebc4230fab07dc9c747d38f46143a3e2c7750c89019605a80648f7f06bc5e647bd837e1f9a3d2c4c91a6d1e0e06590e88ea30b140e540fb81f6040414c81248e9f032c87247378196439a39ac2870ded1cce14381988e0716d42e084328e0308b405746eb864a0582372c4c907091afe2da85bf09f119c633880e68d4316343b1469f80ca3224035467b878200da33cc2b30e4519c6158851f25f519a60b9817700c914d61cb85348ccf07fc0ca461f85ea0bcc30f834d05ea0bcc0638064880b0ff40608068827f101409f806a8ca70a0c326c2050335191e2e384fe8c530c9c37a461f80d6117c032461d862e02ba306c19b17b6065a305c6ff074d17fe2e088231021177e13982408b872f2c122458787da38fa2bec78d0e7d15e683e841920e9157e85f86ff216d154e2138681076d15260ba817301c90ef626c83bd0721151e0f281948a7315943b5453587323d6a28bc1f11a85144e26c83908a17131c236450184de107226dc3bd09be0e42267c0cf097f136c24e8482892b0e5c5d4447d87da0dc4692837f1a6d11ee37e86f688a3150c007444fa5f64bf428f92ee889313245dd4445835e1fe216cc44905b110561b087c487ab17341ea40c3818605dc40241a3801e068a10dc2e908f5041610d810487e30aa442943e98c0a4c820afc6bd02bd053e15b814e87cf12d45ac439b8c0a24c21c0c3c713290d5e06786be85a3180416842d38c020b4a1a4c69525ed0c5634a851285bf0adc16f4313865226aa188c329105d0c1e2e68802860b149c227430385720d22172c3610fb90b6e28e847c858f11941c042c38ade0e6a15fc4bf0bd50a9629684b9090d09ee22c80c484c719fc2fb421f8a9216d42a3421389a20e120f4c2870335057e17b82b30ede16fc39141558452082a0a7c52305bd04de0f0817e8233086c20641058c761032055d0b70832433203ac12304f6203c3eb404d89ea0e42023cb450245010e300832e801f003c0238dcb0086180c02686950e8e02940bb8173000601d2052c6952635013602680430d32003c0b980471b96180c3a380a5090a12243a589b71cf205d407282470d5902960bb8173000201d6032862900cd01361aa85cb001e010c4db871f1cfe0d3c1ac8347110a01d40528e1f099602ac0268c9d1c9901360b88173001e010c02389b71cf235ec2e585c502ea0d9c02684b71a2a2ac46a38b73199e351458283e70a2e0b6c42d40ab868e0d3c0b8817306aa0d644428075014a387c73f84cb0b96003c02189b70e3e011c6e58e791af605dc2e28175080611c472684b70a5e14cc0268d4713862dcc6678b0515621c0c380830705b6053c0af80ab10b902960b980471b96003c0bb80ef014a078403240a58002) (ReplayFast.packedGroup 6 0x34402883210556041c0b085b5028a037417c85aa84530a240d78a7880bf021c53c405181a20144083832102c20344028810705560c840b3859b01ba04f40ae80af252e08a40c1405181a20c840b6816f00a202d401d88930062001c08681610b36215c94b405181a20c8416c805100be058c2c8859b15aa05b445d88c107b622f224cc8af038e22c21f7c8b7000d0b66068832102da059c0b78ad7006224fc51f8941038e2a944a24251863e1c0209cc3691da10346128813901a203743088029030104e61f7825105b205b40b78169115624ec4fb805d01760be42a58145141615b42b983f1000e281c508813901ae27fc24c89fa87df09440b6816907de037445592a487df094416c816d02de05a41f780b512f224ea1f7c25107de03442e0861182de05a444b80068b83073c014817c87df09440b7816902da24ec55289ff038e27e418f808b07de0d2c45581cf256a16ae64d828887df05a40b68a0502de24ec540854b0fd5094616c816d02ce05bc0b4800100760fbc128893b0176020c4fc81c713fe0bbc30e8ad884a30fbc1288029039e25ea128c3ef039e0b6401d816f02d2094417782f512de071c4b5812710ae05f2128c33b066e05bc0b4814501ba037c2b8857312da25dc4b9897f0c221a94097887d264609421f7c2d9007605b40b7816907de24ec4b482f90b550fbe16c803b02da05a404283ef05f22c342a585c1140a1fae50183db1415170601480dd03010fbe16c80bd007605b40b489f700560fbc2b8840901be2d621f7c16902da27dc16c803b04be2c7c07c81271b8a0fbc1bb8e2a85b31fac2e082d9005225ee06e817c85b30b640b781690b8225a43f582ab01ba037c0be8a3f12d6071c4b782ef027205144bd857112e50b660b78169112e1fac16c897300b22f8216cc16902de0b64552896e92f705bc0b4897707ca00bc0d9897106ea0da46fd81ef1d190b662e0803f02de05a44b487eb0556059c0e3896b01be04f44bb8a7312f60dbc16c45c18fd60be42e085ab00ae25e60b78169112e2f8241ece9d03de38322d5c16f02d2152c0a280dd01be25e42b9896d12ee25fc24c930b12dd126635285af0b560cdc395875b10fa20f424c800d1b911fae0b6816f02d224ec3f585c185f201742fe85c102891fae0b7816902da24ec0b389f7154a27fc0e389f9063e08b410587eb015e0bd464d45fd80ba17f256ccb0701d12a0602f8a8095ab02d456a4ad780620aa45574ad586420574564c10d000d2b1622f805f0ae2102a53cc197051111962328a78957706ec0bf4aaf85f202bc1188aa28e0b08c43824aa9846605fa552c2ef26152a8e11980308943128453b461d854e187254ec1fd185d2a4e102880a90b3049c42c4a9181ca03a42b68144951745bc29b9162950f450429b914c950b13f427d851b071d208e04a882301312a0e2b98144950315c40a24a7b824e045253cc23b018929de349848494e70c7c11780ae94e3149c38d4a6f88563102535c67f0c5718bc31582fb0ad61dba534c693094a120a2bec6050af929862b085190b1602ca0a4c14916b1296e1f783e082932c640a4848494a707bc0fb91d6882b105458c42a1819a0a8210dc7ad043504162218104947b03f451e824094a3106c2e44a4d86c64a2a4d1ce4303050f664d18bcd07b208e43464a498d22180c0504a418ec21cfa4cdc26f1335118623082a2947b091c08e80e8934b4bec2df81449227091c07548838d1e244a3c1c4190705107e51e841f134a220c0028949098e357c39b8e4917761e0a51ec00511060fa451e9320941328242474a3d934a107c44186030e6e161c3a7441f934a107c50e4a3b8cfe17d251cc1af026d123e1c1848f031928be0659124922b1a4448a49a5883e28bc51c488391062694441915f147613244418cb3232626244c3914c9477107c8be8883883e28d44418a398f4a454251ac2c5175528ce2638d36945f002c20f87a51ef226240f5913e945b07c4515cc130ea60602513c5190ded28960c08183035a0762511c2830406066a07cc16902da03e2344c5fb04721a2250ec0cb21bd28660d88180942713246af441f88ce107a4e8c7610c5526de0f092d4818f08dc06345538b2a1e8220fc223142628644ee915f13b226dc8ae89d122b50f6621783930eb2081c20f838f0a36154c1ec4a198146455a509c22311051ec633f85f88f131b143c487b0891f067451342238446123a4cdce4310d9123e247899b109d283e0028e489413198c32149d389962aaa4dbc00517d1269606590ec8f4f1d843d389b6922b1d84364489184e209d23d8c5230e41123e24782239312088a247c2230f622694051914b228a22442479142912309cc00288d505ce45245f4914c844726940058223000225244f98d95158e091c44881830302073c95b81c90e6e0794217891501311ec64d289d3141203bc75081eb0f6128264e981eb134a28240f58005141a09cc46a82e700163e1c5f48f82941b002c7c24a098146002c7bf49f58a82003a4e9c1eb0016088a4d2c9f513a6002c7bd81eb134927f613782e693eb274c00589f513b227747c381eb131245324fac0a313ea3dfa4eec53713b927d60f589892289275e0ce813693a720bc00289d30bb21a5434780cb13ad27ce11181eb10a5274e0058223019607ac42980a30e9e27644e949e9a5ae))) (q (ReplayFast.packedGroup 6 0x7ee1728305076a19e40c041c78302060c0d586728353164c27d41a78222066c19280ae807306ec554803882d306f4551829482cf0604176818282bb1c8423b852309050466211864482230664115819a821b180c2d641058a3e14942414103846e032207fc1790d910356345804313c5034630186051c7902ee19081172705023617b876e811716143d582270c6e4d22043c297047a093a03cc5810e521e1c577875a80bf45c429b917c80a30344155808b0642041c14480d10116041c190807905560144014805e80a30344045810702de05ac028832100f2021c046800701aa097c4ae80cd07d605844af859112c211a407c8e2e811b0614068808b020e0c8403c806f055601442d8833d0666168c0b5816f011a023c040895114f2256c1f5816112be00bc2ce895712ce0dfc31e842503f6202441c4087912a00a40438196811701e406882ab00a205ac0b781690022253c46189cd005200ac05a80bb017a03fc18f808b01062b740038103020a06145e6828d02d605a456785b10b5e0cf419d810d15ca1a2c2ed85fb034e1ba43fd8ae110520dfc1d6410d8d9a05ac0b485af067a0cec2f08111034e218c35c8b0f10e618dc3898aeb0dce2b9a082c103063e1eda07fc16b00a205a4068816f129e00a45678079017a02ec4e688c300de16c42d7833d0676168c00880ff15ca057441a810d02321b340b38197020a2b74042800702060a3a0b3c3ad148e20aa086c2ab0bb608a4086868b15c22b7431a816586fe109208cc15d111605a40b580510022034403c89cd02de253c0148acf15a6230c2d885af067a0cec19985a302322b74042800701aa2b7c0b2836d075d059608182ab1056290c0d3818503e24ba44d58aea8233057441a888b00a205ac0b48ad301a205bc4a78029159e01e44e6806f0b6216bc19e833b0666168c008819702ca21cc3898ae7023220ac52181a703e24ba42128aeb0dce041208cc3ad02320dfc3748ae082cb1ae424b81a7075a04640f8837f25d22b843788aea82bb05a40b580510022034403c89cd02de253c05e8029159e03fc57280bb0b6216bc19d936d104a059456e819702ba046457586cd0dce2b9c2f1871282cb05ac0b48111021b230c2ed85e3021904463fb811082bb20949b6805102d605a456980d102de253c0148acf00f2273403782ab0b6216bc19d83330b4600440cb863d02321b34974888d106e10941bf8ae104521ba43898ae6823304141d685db0bc62b9c2958bdc820b0dfc570810b051d03fe0b5816915a616c42d7833d067617840d485e10ff61fdc4148863075a0414587837d15ba18d431c83ab15d501e606880510b620cf40b5816f02d2004403c815d129e27340148465159e2b942f080ff15ba09ec045823315a62b4408887f710c62c3c33e81f703aa3702088c33d067606a207fc5e102de05a40b5894f0b6216bc19e833b01fe2bac1918111020a2c3c5698635045a0842088c323055621a4435882914860eb40d3837f030a2b8408586f1052103fe2f0816902d616c42d7833d067605b412f8637081a21a4435882914860eb40d3837f15c2042c07f82751bd101ee116865e80f3034403c807b0642041c2cd816480f701e4068805102d605bc0b4894f1186273401480c1017e2b3c03d85db0bc2178c572810d95ce1a2c29586490cd501ee0b5805102d203440b7894f00522b3c05f89cd00f2103c008807b030a237c56981ef03e2381c0868dfb0ffe293a086c33d067604343fb81a8821b384c703816b02d2103c2d8886302322b9433f8d25107901ee0b58169159e16c42d7833d0676069c3fa87fb0fee201c4148863075a0df410a816b02d22b3c207833d066605bc31a8b0f15ca193c569807b03f501e6068805102d605bc0b48167022200ac1c7816700f205ac0b4805101a2043456e8ae10216071a114c5db0bc62b9c3748476838f05a40b6825f083603fc6f4407981a2043403c4111929e04444af416789720934068805102d605a40ae89cd15ba0dfc03cce0101a205bc028816902d6253c014807903ca07bc0cb8e9282bb0344086c321020e0572068c05102da05ac0b489db064203440ae805101a205ac0b6816913b60c840b7893911520434003816713be08cc02987f082cf05b40b5805101a205bc49c816708c608a4062834d045a27840e3930b13cd08a60b5816d02de014449c88a902d2276c08680d1000e0c8402a816313d616442cd89f107b627b20b3c16d02d60144454816913b60434068800702de24e401b8237147e27840e389e7071a16e42c8859b018a27c44f6805507b627aa068c16b02da01440b7893902d2276c454808115920fc40b5816d00a205a44ed832102de24e4043822880a301440688167064204340b085b5028a0bd417c834b0b55059e068832100a20bbc17a8167054e02bc16c80bb02c616d40a242d985b2034417a816d02de2a941908167054e02bc3808aaf0c210bbe2e08c9b05b2014454887eb0932170416c80d1064205b40b782ef05120fbc4498611011a4ad21f7c5c105b20fbc06847eb8b820b6402880d1064205b40b787eb069a0bbc46f86110fe303142dc81628fd70b640288a908e0308ac01844998b820b6402880d106a60aa43f88ad900620fbe043808102da0fbc24c80068c23250449f81c71289170616c80d10642059c1f88aae85b3) (q (ReplayFast.packedGroup 6 0x2a1a2c2c27304de3e422bec5591f2a3e5c1cb8f9a8ab31d5c1cf83a523cd15262cb84f683af43c487e84c721e505461608589058a05440eb87868a4b14842414427884e02ca255c403163112662348ed526b9125e2298068817702ec0b14475853a049221dd157084b0b148cd4415a0220b147ff440d8a4603b2203c0cd094e003a1f7c24d137a16340594053824e2164029803087d7000409380e500ae0be454843c380064bc21d7c0cb14f506de0d981b7015d0eb634a860510090eae229838d87860dda1bcc59306ee114c0c5437189061a84243436da02200ec841435f86c60a540e180d314520d661e0803486ab0d2c1578a90869f46241629152868f0e5c1b8433b88361ada007c00f0905052648285d8801f003c0a44333801e26c2128c00f04a108ce0078232838f003c0e342ef801e29ca11bc00f046d0bb60078a6085b3003c30e4167801e059a0d3c00f034d0b360078a248597003c4b141d9801e0762164c00f10410aae00784148523003c3074289801e0de2061c00f0185007e007801e842f003c10b41a5801e06920c5c00f031506260078188829b003c0a6413b801e04ea13dc00f0ab102ce00780b2815f003c05741778a6e0f820bac061138d05ce0bf83770c4e17e20b8c1db047205fa00cc31f0135003e0078019071901260668222801f173c2e280490812101c0078175075d01260248e4c80b70d942124049801a002c0248d8b1ba6003c02d85cd1ba209bc96a8e4302e101260bb81730091093e2968a5a82eb000c334405b80b6387a00cc0cd003105c62e581730b8a05d407684b7019a152208fc6950ded016e13d838d019e05c40b9817507590126007806c803305cc0ba84a701cd005625c8c0e80270ed45ac400f801e00541d583e906c200141b282ee801f0d641a385bd0b9e003c219811f0422004c2e68a37003201241d540198b9e0d6434585cb07ae0d8400c890711ca2434176863b1c29012600985cd002a003c2de85cf0866047c1ac8347042228dc127805b069e4c6c00381e307de0f9414483391de636dc0248f108513173c1ac868b0b960f5c2de84331b1e382470a8e0f1c060e7c165405b8b96173c1eb8359068e084400185d92636016c1bb827b00321cf417682d91bf9047e00a817702e20d3c1ac8097023e00ec1d580a503c5003e1a783470592003c00a838d09d2221c126424f8d2e1a54166401587560e3434c8365002a0d3c1ac824f00761032127c38d0d32004c00a82ab019a0d3c1ac83632516103211ec1f711710066127833b1d950056009801500320db4963838c80330eac009835506b20d1c146819b04221814148838c802b0004009823d06b20d1c108800100260d540b88175002a0a3408a8003000205cc0ba80e7071a11d400c423d8666065a024c5cb0b7a173c1be839f086a0f5c176401586660662009c0150026390200ac04900020d540b8834702ea044c08a828b09da0e32009c1cf002600546708dea8027012400080130a9100560248003069e0d6401d83ab071a10940f1401386aa0d1c14480490006073c00a801304f23b0c11e83e9075508f695b8ebc802700540ba817702f200c40098d9c802b05e400a4019847a176200ac26f02ea05dc0188d97002705dc0ba8015130a004c50d401582ee05d400c801512850b3e37f835e849f0cec76c839f1b3d016e1a7835900b618840f1423d8b7a171430282ce80930124127817702e20d3c1a38095012e195411e85bd0b8a0eac2a0829186ca397a024c291068e05542de85cf086a37c40e780490836338474a404980920f7c1f581cf07ca24cc0228ce11ba10fae0b8817315ee01c456e404982ee05cc4c7895b03de0f7c1f2893300923742127c43b03c216f42e78291086624741ac8347041a073c0bb8173049e0fac7798ea31c2a378420d81ef092d0fae1278359068e08340bb817307d635d46fb8dc303e2125e57b8045131d10ee1a7835903c605dc0b9806707ca16f42e7829108662474127429187560d8c1c6869925e20a4473844258d324c6a166c5bd05990a461488359068e18d410683630b7a05dc0b8834f0b8a0b2400785450a821a6498d81e31be200ec04a42918b7a173c31a806f08720a4412684e90719103698d81e285230a443e3838d8b7a0d3c2e2834707190a461a385bd0c6a07dc2e7806f08720d64106835502e205d41488421148a2cac60b80f11c72388c1388e2687df05dc0b9800100cd0ebe1d58603075e17621f5c4190842380a1d7c3ab0b7a171434c854104f50eb608a847301cd0eae2de85c5059f1514167438d859227d21b6c5cb0b7a05c40ba8363000a0d940898115050e13da19ec6950af90bb60bb817105d90cce0bc8548859f003c1a78347059d0bbe2e581730b8a05d42a480e704ba12da16cc2ef06760d642e789e306ce172c1e882d906661b0470484231dd50cee4408dad07323baa199c5cf06ce172c1e888810cca1b04618863d1a0d0bbe2e785bd08760d9c2e583d102ee05c47798db71c2a0e64176cb2905da263403b897085db05dc0b886b485b3173c2de843b06ce172c1e88e0f1b623bbc78d839908461b02155c5bd02ee05c42e78095012e081c219427b869e0d1c11e424f849e3bcc19c8e02849f323c71f8e14847b0b240074237846630ac20980b2846712ac25880b284530adc113c2310389) (ReplayFast.packedGroup 6 0x1c6e53889950e3520863488603148120562528a768453097496a8aa704521b1a404c35319fe340411c85fa900f138c24fc49f01651fde34984068fc7174c3634735876202ca292c45508c6025a270c4e109e602ca242c74b0c0a1a543c6833d0e8214b415d8aed08dd06a61c881a9071d10ae0938112884f1f8c37b43a38856109a1cdc56d096d0e26302839b0cc208bc46f41118016003479b83a3071214940888003001612147bd8f751ef2124c47083ed1efe21b4052824713ca3e1a32ac4f512aa1952242c77f00163df4088803b00161fdc7a743a387121494088877f00160e8c242803b0e6a3f0c3fb8f588e6b124c2858f84890b0034005838907461dfc7a18f41092a3d221d1c77f00163df47bc83890a4a0444005866f07463e1437f88091ef6067424988e106d617aa1d1c3890a4a002c0068f411e920e8c123899c8747002c0068f4907123d0429284930e6a0674236933909810e263bf800b1efa04440008821033a121423385250efe002c1b383a3100e1fdc7cb83891f4213041ca836b10290e8e0888485007614943bf800100160d9c7a787f71ef20e8c1c484b909d63e143058f6690531e6c14186d490431214088800b1eea20260008199032e097c18f8241048e05f402b930d03b11216292877f001600347a184850d2e3d2479d8809103b06742d54809898232bc37f84c1072a0e4425c84eb074e3cd239ac17d032e12fe0e78b1c890b002c00684851e76091c088877f00020d9c25f8f350e6a0e242ef8f488e6b002c00684bf1e6a04442428f3b04ae091c984877f1e8600041b383d31e7e0e5c65982410972097c07a80f70906069c0708a00897f0444005800d090a3cec12b824726121dfc7a1800106ce12fc40e8f3f1966090425c825f034e046a242d30902221dfc005800d1e86149434e800106ce060c0c0819d090a1274251872310124c0440e8f3f072e32cc26084b90e6a3d2240ec4eb0fe5202617c8144890b000424280eb05f2152a292c11100021494404825d0952048434984490d9203ac17e854a8a4b1494404c00b1f051496292880580161e960068f368a4b097416684910222000496a805726020a04075848903ba069c08d84b908da26a2224c00125aa0974254805701d50e8e00083a18fe616fc2db849d10a90e2634b84e9072214943f94111900a107c9bf800b1ef220140888449071104460888805083e4dfc1c484930f4a002c7b6800b0efe3dbc1cb850b0b4a3dc47a68a23153a1fd2088c805083e4dfc1c484930d3a1e94005836726121dfc00383d30bae202441081110e3a0e847e8850b1f6d0e86005882507421fdc7df43a18926002c37f8495121e368c6d387b508de11b41d083a31f8215dc2978947103a267435389ef04961d72088d30903d20a1c36a8111064e1fd2412c00b1e9d208654e87f51017080c40547f5a6121fd2404c00b1f2e3e6c1cb8ba90b4a1e0c7d08f5313823e7a402c00b100a03347bd48079ea63e641b2928a900b26a41b280068ff74aa424047eb8b1615121c4c7eb13521fec12e8a190f4a4b540f081cf059a0e2420f937f083e002c00385d50ffe20146ba84c31fa520167dc8e511f751ffe102850f0646066a3fdc7eb00163f2420f83890efe001c7e783631f7a1fde20d871487131fac3d2800b07123d847e4841f0efe29347e78fbd153a4c241cb8ba91fb6288c3fac2cd0fe3095c05743898f4a002c96a825d09220b340ee87f1000e0e241b18a930502202c0d3820302363d5c98c8f5e8fe3002c20f8f7a87130974166849125aa4c0402e83891e9d1fae1b292f48f4b003400587f10fd63cfc3bf8f43000e0d947a08f3b001600341cb8ba91e9232cc5d587830f4a12e41628f451e6a3d2c14383488fe3033420f8f408fd70d8c00380cd04463cea3e3c1bd02fd1ede85590b1128e429a3d1d18701b646023c3c41b0ffe2c623bec5c7269d134e2c884d28eb713a43abc4870ac3120c12689bd0b1a158441380b285b30bac16c47318b1a114c059472b8f42163c2ca84808e53149c38f47138a46289a380c341069a082a373c0a314991b064138b588d73108422646b5830200dc0708b588d4309fc14181d88cfb09c49424673871e09341d984f10165043e15a81c4818b116c1eb405586ee2d64229823280730dcc093810f0072117c02a80c5046613c4339466b961a15c41b08007030601643354673824e0ebc0198159017a08ca335c2f5028919a614381e90cab134c08d464f86b61fca26fc127006e00c423183ce877f137c1df41d1858a0742324cb9301cd191628f80e68c7709344de827a8c7319841268775264d05861948160855308e415480ae8c4308e416f85ef01a918763c686050cb500ae01592fc82cb11040b242d78f560b5c39688408c230c9c3d1460fa572262c15b8cff1a7117c615b80ae8bdb1a4c25486768bc708e42f8877c8a1b14341b488b28bc317b459c407b847601ea2e7c3c716b1058e2c881628b9b11a42bb88508b3b0ae429592fa82c316740b045cb8ad2116c059417588be05d22e2c52b05721c7a0b2c57f02c917062f983050e421a3c36444e58d2e139424345bd8e46071411892d48b63294c84545af85d60c6405745ad848611bc3528730876f0edc0cd45ab832e06640c0817f06670c7c19943a98cfe0ea22d1c1d5172a1cac0e545898e92)))) (q (q (ReplayFast.packedGroup 6 0x5222bbc6a1033107e695781f904be1f12286c26f0a1915d658680ec8ae7038412992fd16b115b634485f4869b15b41a690868adb07bc0fb91c0829f053c075452b8dfe1c2c53e450589ea0d441d781270b3602ea15fc39f03420afa220c563044a151211ec58d0a5608f42b18854860b0a1c08d4299872e0d1c65b838482df14141824075853201d2045c16f01150b8e22082e28abb0ecc360455b856e16f22abc60114d5148e3018522888303bc4c042ef85de060a153c5b9088109de153827687ab1efc1ea4079819601e2028c59b00a1010e2f780428aa31a3c4e4429184ba0a422a7c60514dd069606781a48a9b10bc1c745438ac61cc2295c5210b95148e34887a688c71bdc2ca86f4818f0c3420181e1026e21b42f1932d05dd00b6231802d018d0d76406819685df05fc58c837706ba18cc31886010bc50a6e000809d012e0a6c17781d28a1b09cc8e244dd8df61bd435f88350b2e126628e80b285370004292829a88eb006c07e44698b261654330445f8b26165432c444b88ae1982223c78d0da911062e38835050a13da1a6c1f121590cde138827321f10cd628c8644863b1374059431b86361d22187c1d5256d0c162a685cc85c315fc17042f9881e123a177c45f06ed075e0eb82ef23a213248ed42ef899613448e442eb84e2446a174c1ef03ee4772171d0d904e243aa170c50706fe11044f4881a85bf3fe47ef81f51fe50b7619383190e810ae62ca831c8567114c398827b1041007e18c801e8553158c2a085b908110a5e12e891484ef0bac18b82ef055229e212dc25b015d08f62b1858d0a81086e211823c82f7162c27f85bf0a8901e6026835109ea0a1c0f48733023617cc19286f90cae01e20b6c28304fe02ba0a7c671090505261f98264827307dc110412f8cca184a091c697090d047e58c837708aa08ca07ac25d01d5035601d80b51045029e0ba81030113118c1bb408783860f2c0b9407986a213d408f86d30df1011e04b86eb013101161b286971305010e0c1804504721a2c4f182b700f2011c28182df00861c8203cc2b70bc2010c18240478472278c022868b056e035402380790d62260a03cc6c90d1e0ae439085bf01da0be44368144808f08e44f18627008a1a2c31a8609056e0354181871d0e46053c36685bf0b6e14741ba89830d2a1a5c37086e30a86029c00880ed05f202bc180804700f215342ab85551a4501e6043812300f20224097887710fa4d1450b878525d211d43938581157102260448a5d14be295c2348139029102260b680890b42111c9748c6718ba31a4445846901ea210a044c7ab011229942bd8c7e80f305ec974888b142e01e40b684750a1a111c6354079957a01e45608a9508d204e4044417b8af616046ab4123824635c45668d0d1aca05b424c41238f5a048c5318c85190231b4630816d088e03d42e64123825e1a9443e8a1708ea2afc5618a9708d20da49184087810e31dc55081231a61021e0438c751a3e2a7c64f830f08e9021e0438c731536048e23a87ef025d021e2bd872725d2222444589ef142e1d74097833518e2296462f80f50245011e17c80af060218d430480471a2e346c68c8c6f0aa215ec39392e905c62bbc3ae404785f202bc18080110c6a18240bd8047010e01740a24047808e35246a28d4b15621eb42bd816d14c9011e10d8d4f1aaa2adc6528c7d0aee1eb40b6829701ea011a10dc58101124ba40b6833711122acc55a89ef0e4e1d720bdc54f0ab635320a4ca5914ae188453140a7838a193416440898b021432043c447089626b203cca9f088e2a52022c0d50bae01143648303056501160a784b3008901461b180890869011615b82390d16060c4f1852306c60d8478487210a56053c34e800501aa02cc0728045005221b408140458c4e180430482b70292077c3cc85750d9a175c30086350c1208e4057830100a20bbc18c86fb0e82162c03c808711f6229447888cf052e01142ae82e0810f156c0438899014e231a043c2dd0ebe21dc43e934526464ba4479808711f901e6477891b123223fc0bd88f480a30c043cc85750d9a175c30086350c12181c0dc85930b1a1bec18b8283038a014403c891b113a239c46b891911fe01c413b40798436231446688cf1196234446382e30a9e01e210dc4470aba0ba4022821b125a24dc283850c85d3229444c88a1114e0ba403c41498bae0524464834d008a226a295c2f90ada02bc05980df0a2217f4019865303891446001843102b6082404e434d9192086c48842b3800a03a206ac15f01aa060a0afc2350c4a278a06ac0d505ee0acc0af86bd069a1c8c2df851d25f218940bf85b70b7e0d942eb85d504721a2c057878d06920c5c442450d8f56299223ac51108e910363d58840869b0acc35e871c857314ac15c87208663111c2aa850c81ab186c06a8695081a0d341a985730e4616fc19887728ae7035430d876107d21a1a206c0d50c360fa434540d58c36057c06a868f060615cc1a582fd081a1c8a310c7ab0b02111c53245738606057c3b7856b0ae603b2187c7e1061e1e2a06ac0d50662278c1a6876c81ab057c30d871901aa188411a817c8c3720e4390871d0b7e1abc2ec861b13c61a1c1a68605106d20e61a982b3056e278c312817c8933111c1b48498906f1dbc3b886af130520d62dc85c709f120ae21483b125dd) (q (ReplayFast.packedGroup 6 0x20a20a7c0cd029d053626c814c878b183c1e28e3d06a61c7a2c0c60507261984234878d150910361388241048a29f42fa818f049609241848581033e1032288c5110a8115ae1ca82128a77134430544e992b208dc214c4291b35133e1b288cc894345741f4915887730d8c4c1408f811e4dfa0a6c4e3077103464df88670782034205ec78b0d32133c05e814c85731e2c0a640bd817a0f3461f418980764ad2068c4290d32135c27481890a7612842b582b901a2340215cc73f05721d1a438c2bb10e123ee7d589471f6123d67b183e91ebd22ce15b86f48acb181434a878d129a15923d5c27904e9155630186910ec20b7225dc7530f61112e1a681c8842f129c10b83fb031110fe302878d0896187220bc4a70f5502ee34c835709d6049c20b853d0175105e27583ae86630f841f1846f087e105c2aa8331070a12ec45948f38b2616ba478c717151e1bd23b9c285069115963c686950c0a0eb43a085650ee522be45783148d4b1a9431648e591ca41da477c52d06ad0536067814c879f0f3c03648e789520a5a472d28b20091ade2018a6c8a8713442a143c78d6e46920e9c1d3078d237e11b84f112a5202687590e314fa43a2068c80901a1158634c856091af2f44555409186c60a1c04848ad863a22b2282c0cd0a091cf6276873c887b088421e82e691a3464c37f91a4919f1b945f3483d897220f2466c03b25e90ee605983b909ad232e20c86b6901f1e34302818f031a097c0f28349101e1982464c1f1118f106471d442784be109a462d00b251641f2461c58f10d11e0e1cf878291830f2c40948b5916a420a45dcff1149a416a45bc17706de1ed245ad28b202122c61ed834689c3138455648af8dfa1a9a446c4190e2920560f884191411123e0a9840f03ca123a3f5c17719921ed211ec23d25391b0e1b08982894b129453488150d861faa3d5c7ab03110f1e44683c691570d8498d47d185a21f440a948a9a0ea4a2c80144d789ae0e42298c395024e14c2453c7c3052d2296838928b1ffd22764ce9148913712e4556456189d60d5c0678560908312d414b46698592270a2ddc0c70c0216ea048c19b01960d4427a8841000e02442cd866886b30d640c1489984ba4b541f392fd06b104c612e92d5096a04c244bc16d015e18a40cd4895839e009a3e1c4890a1515d612e92d507ce00bc1ac4465916a1d341f28cb480731f0c6d7836100724ad21afc4c717490d6625a8575163102160e1886706be4cf41ac808508c91cf634b8365019e11ac14381230df617642c7873d0ec51ef655683af06420a2c12983eb0f7916462c883ae9127159c2a24765891232622a1c76507090f1e1e38e770a26150c126488d89d2138c26c84a50d861eac05944d789ae0e3a3adc0370b8a17ea282c6970eb5023e27a83510a0a023c1d7488b89d607ac55683af06421ea41454845898e29f2371c49308de0d1c1ed87148793103c37142678792099a0d9c3e51c7d02fe2b88059028900c605f81b30061120627580cf0901141e1cf83a5205502ae0558421083649620b2c50702c912662c5849889af136416541658afe0dfc0b2884509ad1e862cc87a09113164c059488788ae196a442c9350235220620d880c90fb02ec08a46ed8b321bb20b1c32102c521e61328b551c4121de1dd80b290e7078401348698de621e437d4851a65a0bba421c02d06ed210627a811a8a430ddc58c81eb0efe14841eb483d819a1d5a11dc09d013600ec11d80c910ce1a3241cc27105cd158e2e9865c83e711fc25380cd0ac616340f9423d89d6093406784eb07220dcc11e8480906f0004023481b8ac615a424042f785860bdc3b8480da2a20b148be42f385e6078a23fc4a710010f1e252869308fd01561e380549003033424043cf88b60f3a24fc519093d1ff6933925b0e9a498a3f7c5d3080d1f861188bbc8fbb0b2c6cd80b28d871a4c361856f1ced1f3e1fd83768f9349ec05947c593c61f2411c81968f5b4c1405947ab87622d623d3c51b0a322d6218ec4ef06390f161da856c84cf0f1405941d3876a4a62023c0470192074c1a282668f3347d43bb91ee8f171a6429d927e8f0f032408182c706a6375a17bc2f703051e161fc83c506ed1dbe34989828edb0e542604765872a3c520a6c6990166053427384868ebf108c1c1475d8d2e101a398c57503051c9e006800b1e691c8637281ca8ddb1bb43e7444f81d6113c073471d801a002c799470b891228f2375c17f0e1e1b4a371ccf516061b8a372d16f058a453a371c1a10bd11b867a981ef1f11113e158844e8da737340f182350cb9187e00080af0c3e0b32360c1ab035a02ba12dc1ab035a096c16642db876a1532156c2db055a1ca41c8461987da186235ec6910eca1b122f8c2310be11ac63728cf310011abe245817e8d4b1d2c74046398fba18e2345c4b9084d1a2631d86f28d0f0904123930319350e6e07480e5104e0e6a1fbc5bf0c9108b617e8a82810700dc0188083045a0fda338c41b2559196616292ce8caf129c3c34645897221ea310c4c90201186e26784de8c271c046e645af86c629d2157c2af0b5d181e28d84f88bfb0b444c980278c02009a0dbc1b7032d17d637f86d88bc3106454645cd872a103c97745138766144a2e5c1a11cb916f61d9888e8a7f14fc9c1859b0499168615a87fc8b2b03348c2414983aa) (ReplayFast.packedGroup 6 0x93c28b8013019a2934486424f81fe04a48d4800b1f12004c0668a4d094904a609490e7025243ac07f8f8b21b104a6094801300de119c1b19169001a267c4624129825203fc2e085012296145c34c801308ce44f48a491430c16213c25c8a4d090e093c7fe412981fe04a42e0c5c10a02452a2e0c51709b309cc173914c825313640948a0d22d904a628b812889b31e2c26c85ec882f0b9c8d043c587fe0f1207fc73f082e436c20b80ff087a43b220bc1eb082e3dd4005914e882f03fc20b81eb0222233a20bc43d234d03fe20b80ff0d32004c1b190dd26364394051928b0ac300347f840ff882e03fa2a5c19d264903fe07f869900260d8c8a7931b22ae028c945850d801a3ffa07fc0ff0a19136627184d9002621dc26b450d8d32004c1b1916d26364664051928b0016403c7c2848383aa2c7460040ff9d421a641b1931b002603fc8b2918b01464a2c1ddc00d200d03fe34c827301fe120c0058699002603343c5875709ae12e426c84e314fa02cc1dd8f82890720f424140ff86c603fa262c78b0299128e0f581108903128c240448d891a22e491c938f247d123691d938f2481120e246914e8893168497d40ff8d32131496a8aa70952048439c80fe86b7103c45c42d78e5217da10bc03d000d07d61d887ce834b09e453e40bb92222412009c5050026105c05d414f8d3203343c584a70cea4b9c0a7864909b2152c1a592fa82c7033410b40bb8176004c5f1888b03d6058c0d28727121a129413c891b03ea0034957902483eb4abc8f741a582c602ec44581eb010a004c5f18699034a417c850909f0a2e42120d2c1a521b21bcc88484210d72349488341a5a27607bc6a1920f2432252c0fa89d72425058e0d280bb111607ac0098be302c6416c83790810a2e41f20b1c0cd17c61124171816304ea43620b1c08502c6467c20e914a82c709d48a491472286182c792866c8177058c00985610d320d8c05d82d7263647b472885c085af02ec06680130d320d8c1ad877f0eae0b5c98d84b90a1a120c88a8e51004114368b6848da2d6182c8b2435b86b61c6c86c435b8a1a09d489e40bb8026002c08880bb06b63da45d18915001604443708d4286b7123438d811100160d6a246c11109191616819860b205d0d6e2c28274847b40bc08ac0091f51004e28280131116004c11e811502c720948394115802608f44458013019e13ac32c877f07221fcc413852906b612040b181148cb304a433e914f0cb245ba33ec12900163dd400586591f0d0e263d28009200104a67b9800b2279004e009812920be41b4835838903d620e482e4389802604a47a6800b20c21cfc6c2867d20b904a61c48e990712004c43e8d85131242840948f5290fb0e2439f83891b0a004c84a909310fa42121c4c013071207ac47f898920e1246e7f0800d212d23fe84a909312fa42121c4c01311fe0e2448e826f12360b9c859491da12e002c7a9491b84de002c1738f648e3b1c747f180091ea923fe08890b3216225f484b43899ea2002c843401380260e2486d47279fea003474591008713004c1c481eb21b222448754389958e0e2238dc8910907446c0058f7087130e2400984831b0a074c38d873f21f91c6e39f871b0b7649ec3b5828f21fe43dc87a90fb0e9a1bfc1718cb08907120c21e90d88713004c1c4872711fe0b8c4d147ab84e2268a393c73f07131c9c7fb80091ed5004e1c4801303d644ec3d5915c921b47cc0069028894b404c0068e8b2351004e1c4890d243a3e8c00591f5019a129c39f801316b212948dc9211072a0b3c90d490d958e243248ad1f300163e82489cfa1001240a2488c00b001a3cea486c389121a24442dd927b1b0a074c3b5871b122a246c39f8f89236246d404f874d0dfe275435480cd094e4a74562891292371cfc8db49158e7e46ba488cba30222453a486c357120a1cfc486490f9f360024811490d9f12002480949059f2a002480e4449819a11249bf43898d760e2247fc0cd094e4a7458692a30ae6039a47ec8fd1f6600347a548fd8012002c81b48ef8d2612a411447a58f4a3dda466c8cd1f6200347a448cd8012002c81a43898712233439f914c919b0e246c2873f229621f61398467109e450c252929d229209142fa83e50e5a0f8239fc0cd0e7d212e7b9853d80123ff21c4c389090607ac8a64483a2de002c0888f9286af002c1ab4389890625f41c4914a890725f42418fb102223e42241c00b22d90d5e00681111e7106961b1803d25e902ee27580cf0d320d5c29e887d0906069405d467da0be41ac833867d1e9904a6948909c817702ec09480e1044d1bce88086f323dd1ae635c81f513ae3fd2379c8ef0cd9089e0c08227030515ee2bd86f2905303ac382c1810e0a060a0bec5b302f91dbe1298180836f02bc0ff81b68e7f3a64289873e85af1a4c16b84a909221dba403c7f103051dbe12e815d0fc51cfe98484a7253a4bec33580e68ca3066c0cb825f033a14aa2e0c02123e515ee2cc865108710e260d782c510950d56029817e81a70674260408581a60d8c042800683e70d940f943098f1a0e220b5c30902d50ad615a8354882f033420b408f8196023a2b7c49b100d0bde2b782f68aeb15d4553442b86ca1dba16bc36514410abe065842a845708ac157405188b2014215bc2b70b8105ae2bd82d6829705ac0a5460f8686))) (q (ReplayFast.packedGroup 6 0x12d41f38aa714aa09742f982f70d9507ce0f9929c8353004c0d441d380260dd203cc1d300f115b601d8930871320141c445538c0627420a7c013029d059e0e0816683a7032c0e9435984ba0d62293c0cb177107060e0876e856f149c15b41a589a20692295c2c50a6e16b228bc3ff1829144e296846e880b1a443c688f0827f04fc20284e0890b124c2368485097222ba283c2330b9e02ca167c39f059d127624e86488a0b13445d244eba60a237a271d16d1966464226dc507205d13663c190c287c7017c6664305819e0c12152c0cd083621ec15283e289af357c152928e89a719142f644818902494a262c52907ad12961d18672890f06743b64481883e4892042d0b5083e429203cc0790109113630086c30cb61bb432e443789521b1a20ed2330a5648aa20bc73b22b9034624480d0821b04340ca44138832292a1eec79923e50b5e16b85f88793096436443c5859218ba1bac5b90b8e13ec415435d819e0dd211cc35d0472205a1e0cb59082630ac4ac87348267134409943bf8a6e332c1ee43bd86ca0622182c4ed03d20dd42698304876b059423643a187a215b21bac4ed024506ce25381b316310dbe26387c3139d0d6e00b807c866f0b143f642758e9a1852111c39f07920e0a042c0cb009a13d4143864e80f73a6403d8013010a08868a7841f22a5021603d914f06c6021403d8ac702530034452408580f607ac89d407b9d3201ec0068084811f09744144085825201ec110808f066e02140098223200e087c0549193149a0b1429b907904ea1f9c0f788910d76097c8c68c21232219548714337810a004c1118363200e293483c81ef11224644052918b07da23842498cd3231d023e1b1801300f6088c00382210252023c45b8ac706d9067e1b180a4811f01ec094819f158e004c111835b011e2184807419f958e004c1118a4d1bde0d8c0038185066e0f841ad808f0f7a420425c8271254e1b7436f8d951a5e1074383819f02d50d6e4c488ba866f0f941f6836f20f6180c0f0886d25aa18c412386ad20fd0886009807b0252088413cc00d20090886042801304460d8c01f88e522fe07bc448918704424624052918112961de48c1414d83de28aa03dc129029a1b9447190dd011e01ea0a6c08522ca0d8c0a683e9014a45a48b381f1256e05247288db3039e400442e9072829b45b413883631312090486e8247029a060a127c3f302ed04a612781eb04f20d8c009824f044607ac0948007229600fc3c08337043e2a1c05489b9149a023c29f8b4b039a01dc1f1433787d2029416dd1471ca24512094c12904f300347fe412980264504042914304f2088c526812926fd09e68a08a87137210dc8a64129928e4514094824704ba2272127c1eb227908ee0b6864c83a701343998287005e1c320b1c3f504c9053e2178580829b0fac95a412990da00f200cc019051501ee953916c8027053403d84db00f616a4207801302520b2a0a6c14d029e004c03d80cf09d6093428982cb10364a720a7c07b019e13ac1d0414d80f613ac1268013077e0b2c207812987c614b4240410187e60f8203dc50500f503fe331864081a309cc1208833074d028e06692fe80f70404051807b1b0a021448a40a3820201ec00980d101460b6c4df814d2201028e08080d100f603fc877910903e2028c8868163220204a40a6c00b1ed104a61ad88668147004c1b1805b1b0a441c88080a325160c3c7fa40d180f6040407f80d10252004c0a68393085e138c1278013072612e4975842f04f2063c36e819d0dfa350c2fb81e526ae08ea0a6c07b020204a40b1814d04f2053c0098bed10ce0f04207844d031e26bc812414f8a2e04a20a6c51723dd04a603d8d85020203fc03d8085174503460688be300b636140a680850d32004c094800b1f390536009846723de47b40f881c903aa40743f48a4c81a3361402d8699002646c48d480a30eae03445d14101802601ec0a782db137e0e4c0a6810105422332080c07b029e04040e98487002613141c9424f85a218441d4414f80f604040a781d3226e07c412782212271093e009836300b63614898911b01464a2c1878ffa829f01ec08081d3049e053c07f828f0152439c13890ed058a1ddc64a424f9b0a437402d8013049e0084897424f86c607c487280a325162d5c7f841d39312040607f81012295058e0e98162820303fc08090d882c7004c1de8162820301ec07f810109b1058e21483b51a72364c2b78375078a135a080c69900260334080414f8aa61e84126412981460406262875680f7053c86d814f22ba03fc0948013029e44ec13c8393097210bc0b1860102021b7c6a181470eea079404d865f00f61a320b1c2790c71053e094833702c6053c00983930972093c875414f894a058c137814f082d12960948163029e0cdc0098393097209bc17388d10db9058e0a780ff02c50cde07f8129029e0d8c349898302c6074c009833721d6121e13882e721d90cde0378336882f0b9c8d3433784de0d8c12282e70dca10ec00680a31169058e0b190d8849f09c4404414f97c604a607f8129227645648ae851721b504a60a780ff049e04a419b913713fa49da19bc337082d04a65338128849f053c7c5850121d5053e07f90d9025203fc0a7816389b2452a0a7ce9902c6053a094c0ff0252093c87784bd2211093e09491590252) (q (ReplayFast.packedGroup 6 0xc3c0a582bf071b013402a88611f7e002481f430f809a0154118cac710c242fa026c36100320fa434a818504520134187823103ea08dc2db84ef0f1e21a2187c01906c20fa46c28230857f0624147c98921bd08c602a81a5897a45da026c0190d2a22ac1b0801907d2015402680a700f609ec4ac842909622c641f2857107be103c1a88230814f01bc1b08989143a22a48ba830f22ed01361b0801907d21a540c2822900aa029c026814d897a26245639068814f2b1c7f290b9061e42ea026c3610bb201341a884f503f60ec42bd405580aa029c00c8361029a00ec0c482e307d6481c5b4920907d2036c906414d814e0e3428b828f030a00641148055082e482c9068b692412053490282bf1f3210340d29102881b032c1dc81270819105e1478055082d10363b28648871b0a3c00c805507190e76358873b22150e368ab80db22b90a3e1b0801907d2015425e915880ab0154053836103120a3c15b42e38956100c0f0886d01c601aa15bc18505c60a4a147c0a700aa0d8400c83e9031226245b490e682b312f48734055803206141148054829b145c1c685070f2610c41d44055856e05345b48159230e0a3c8c282711cb62da405380190e4a10344d1917f039e2c7402a42b7829a00643d18159814e0df439d900f13120a4c875800904be3e141578aad02b21e9c27b414d80320d841f4814d16d200641b083e91312160415b90e6829b2da48c18b69029a052c8ce8e6f1ce64654805918d07e604043f6829307be14cc29782bd058209842088b571782207c0c38709073a17aa0a6c58103e2231c0a642298d22113c114447f90b205fa15bc7a9056e097c14282c913450f8e25e848e845312d42ba822883e7038c016806c814f00640f980a706c20fa40638ac707c5113e25a83e7154e09744cb43f7880621ca1f1d07d119241ea053cac7014d0a3e8cf873b23050896563907083e700641b0803d158e4ad40f983e9014d07ce83b907d1426416a053d0810e7641da01cc34104ae059a00cc039019a0d8400c928b0072004c0538145958e41d2053c039253a129c5ac839507ca03341fb402fa53a060c58692a2803300e42538b59253a116c0668013005e0f8c0538039019a4a740c284a716b21d7422d8225005e0e043fb87870032206c00985b509fe15c4073810907ca07cc4069316814f00e41c0875d005e129c5ac929d08b61fdc3c38225072a03340c280192552206a00cc0190a0d00be3d48039253a1d742538b5908b6033411281450cd6039c017817f05920614293828f0152145c133815b080e189c053872b097e0caa1fbc3e10a5a1fea1f1c3d707c60fda112c44f007105162538013044a0512205c51b07ad0ac625380cd00263c5494e885507f62f520f9cb8f0135051678a929d08b611fa00cc4a7019a19240a292fd02b2139c08d81f3003105161a58649028a0ac40754225844a102c2df85710a4e13fa23fd29d136611fa227c03d01450f8e00984c51e29017e2de89550f59013e168859902a500e602786090072017c305804f0c1200e402f83e307d628d42e743eb8d62436a13dc9590b7a1f72027c04f04f50f8e02f83e324ae47dc4fe911c856f145c1f5405f856e017c2dd81850772091c2f9918880bf16ec15b851700be06141dc8257028a113c39d85bb0fd60a4c8d385a904be1e142938aad09e608ca227c7eb22bd0fae3c284e080bf017c66691708773060c0658361256a0fac0d0438d87f20e3215bc1310772021c0e085bb056e113c30a9153058a28b482280091f8d113e09881c107720adc04385bb089e12941628a2d0b03402c0048f80894b232c7cf80092049123e7af80091fd5113e8af91a1145a160420a42b786c218044c1867f0d3619a4169879b091d04c625a92d507ce2a9c52a825d02620b0c15b43b9810e16ec1f18fb5001240e20a6cf7f00124022053c5d304121e7c32d4039807236142278517030a01ec08785bb0c2205341dc818500f616ec2e084a50002091c0c18181044e076c0538343041a208a0a6c07b0fd605344fe8631958e426a0a6c631058a05347ef80091e9918c6563905e8c5f3fa40048f5a8c2316ec30843b987260ee4982831d0d35185682480091f99184603d85a8889f00e4227843b0c221fac47191268c232774903444fa266262490a40399b0a032c01c827b0a2e16ec1d5844f0b7617022f9c9e522a517060c281a1048e12964f2890f08f73dd42e59158889f00e42d443aba60a1574252433f9eca00247f7427ba3361fac8c040558a2e0b440a984310756015413d404f958e013a15ac1e50412080405787530e1d06860d08180844742047c5907c83430ad4113414b83860f2c35a404f809e182c3f585cf009f013c1b085c0809f1fac02740b184be0682027c5f306c2420c95a8189089e457c2d4801122fa464c7438e8306da33340ea87ed07e6292c149852f05820af45e0841104c20cfc0a5882d0162013a0d0c1a1073e2e94111847b0bd517ce3f585f306c2420c0c485a88be7070c460444f889e17cc305d153131243822f9c44f13ba173e8af898921d9113e1b0844f0b8341dc0c4918922a60b143f69004889f00e41b0844f031227742d4d0110b0300247c3444f93ba420a118c837089d043e96a8aa706b208c4087447b8972174c23d456f85ca1c8a232c18102fe091c0e7846486eb) (ReplayFast.packedGroup 6 0x32ca0b2caa7033a0974348816502ce063c4c4825f04e2464438a8397196617ac00584b90dfa1b1c244834702de3f2c556912a82df0f6c2374167954e06740b38e5d101e460a0b3caa7033a09743488e5d101e463438a83970bd61bf43638489116211ba0b2caa7033a00640b28d2f22d90596553819d0032013e72e880f22d100e6027801f0072029c8b8917b04e24a9c15d917322f2053e24986ff257e17d4353852d0e89029e00c8152809f007c01c804d0f4628cc0278715072e32cc5cc927501334afc24988b0809f49c49398d2509262eec1bf86ee809b218402740398072007c0264039803e00e4117809924a2493c0ba924c813308bc366898922ee07c414d404d8f1a1a5404c40398072007c053804d02cd051620f882e814f1b340538989028a07149378f051e0249b469283ed250e32cc208816f068d05164c4806f0526097c0e28d37001612e40a7913502ca44ba01cc039028905d61f681f11b6503ee3c68695087e19843be84350b2621a201cc695003e00e43c6809982ce0aec1218245048e097c0c088b30da90136407819d125e060201cc04d0d2a007c01c819d030205fc123825303b21e445af86d48073007c01c818d03de41e42bc8714809b06140268099033a203a04cc18102fe0bcc30982350c39013604c818d009a1ea407d4099833a05fc0e78293030e0722026c01f0032262401c8695030a06340c7825f013203ec0ba81bb009a02bc0d1c7910da905d60c2847f001a0b7a07dc1ef07c5013634a8257044e1c140264099883e07c433d404d81d6039438984b70606049c35f86f68073006401c819d030205fc02680fb04a602640ec40fb833a06041238185069a061c93e816681331e4434a819100ab097c36a404d833a05fc0e78181003206141798613046a18740c2844a807306140c6880f0699007e0e0801f0d224b54553825d0386013401c86030ec20a5c16486c5095a12cc16e85ef17d2154c00181750566026201cc019003e00e4553819d00aa34bc07d41a18412055c04a40fb8386283202acaa7033a34bc027c01922d9013600f8aa725aa097434881c1003201343018761052e078416486c5110612cc16e85ef0aa6102402785b90552148a026c019003e00e4026823080732a9c0de81c304ba1a440e080fb0e2e00e425683150d7a1e3405786f5050a0a444e581a2809b007c55381c3033a4b540e78019009a01540d08d2f19c2002c7b141a199c21eda02ac6050d2206143c68717080a154437a81e508d20c2421f8434809b007c55381c3037a067496a81cf04ba070400c803919c2015469781c521a500e634880fb0e2e12b435e80af0f22154437a82a70741007e0d08039003e0e34026820b90c245ea0b2c493177626240b28d2482a72184913404d8d2a1e34170401f8072068402690b503de224492a878d07260ea40a9801f075a160c44a81c8809b06840e08019030a0134027801f04160b4c18f877d061e0eb41a4852d1595013601c81a1072608c201cc1a1007201341c6860503820ad417c918704e234bc0ce818102fe1c3c123823f05760eac207843107060e542fc85fb0c961c7c2df85410fb50eae30286d30cc21e540ec42f982ce203c15d819d1ab1013601c81a10c6a070400c8185009a0be4027820b05a61df4187c71f04c628ec0e1845507a10be656390c50042432a026c6050d2a0fa43c683930752054c0f2801f0e92163441d84ba80730684026830f007221841c681c1056a0be42078d2523310be630281c10032197433086830f2a02bc12b8183109207644664039871a18143c681670072007c330840f261624d41a4404d834207040c2804d0cfe013c0f2820b05f20b4a105c2c90f8e082a026c30f034218d41c9886113122b1c868804d21a905960b286ee872718143c681670072007c21f8661086a164c9858348861f068418782b6871b07041008795059205fc0c181bd0fe10c3e00c830f10c245b2187c6950f1a0804170c167057600e400f861d26161bd42f78d58856f0064136cac720e5013e33f860502a6013c1688795086a114c1e242018402054a0b3c78d0d2a181413685650305007e0e0831902ce08ac00f817e8403070410482010592201a0d0c1a103490a6e72b91791ca645d42498bbb257e38ec377852f05c108be00c9160838b10641c1836b1c7d06860d08019102a45a20d0c81523062624149825f001634dc25c90e7029f2ab47c040a7803245a400c81f1118e459a02ac185069a2194858404d89261bbc1da8d248033006453380a7038a01340c2801900aa0c3c15b91510aba0e4c2179305071a145c0b883ab0166053c2a78597041208bc14d81a0871b4c14217854d072615741b083e90c0a4d1c2a7865d046e13ec10086eb26a20ee2187c07b22a10ade0e2804d08f645520e2c04d00aa36148a840a7844a01360e28361009a029c0c482b6814f2184053807b009a3e14004900e8343068412987f084471e4c3e641c590c20134149826f038a2b1c83541c5809a029c0e284eb158e088a0e2c861014e01ec02681c5057f2b1c7b141c5958e052e0048fec814f0c3c02a8361057e029c28b838d009a052c0c2801904520154147917b22f210348b940a7861e0d84037801900aa262450e80a722ea4b0445441718806078409b87b3265a05c40e243eb87ee031a0a5c05506c2))))) (q (q (q (ReplayFast.packedGroup 6 0xa3a090c98900163d9a07ac019071102f600c80bd04d9015609085ed00aa162c44940bd958e209205bc25d0e0a0152053c41b0842488a027c0a71521012e2db858b1185010e4c490dc804f010c00f802725aa073c1a781ca8087007c01392d5008607840e780190096072c372843b07da05dc8af404b803e4b540f081cf0032012c3a8804f00f6466c23e917c809f007c0058f8680974b540e7875122dd010e0219153004e4b540e78751003e010c00c9235001a4122021c02725aa073c05b853700861d4452d8ffe808702dc0138aa7033a4b540e7804b04ba00643a8901d049e47b40ef80bd0f520b2472e8cd323de079402191f313a6200c0279100817b006405d40b7803e05bc013801f003203d4545801f00323b9c772869d0661010e300868f0f3606e432d845702be010c362404b804e097442492d5039e006402587510175012e00f802704ba21242d440278096009c8a9404b946a012a013c027116e012e025801f2311012e013804b016e007c563915f10da091c0f0803f003e26246ca82410486002c12f91a71f0e0db409f8450816f012c013801f234a007c56380b70396073c0c182470486485485186e708fa480a05bc01f22be2b1c249801f1312002c2128f8708a2420c29886ee809b095c0ee8182804f006402580bd004e01340f0886d026e091c8b187b3030a27945638177212e0f9401d8a6d016e01a2026c175029d009e0a780bd0032012c0c381e102ee0f94013804c830f02f40bac5370032007c0bb817523e2074491e417582ea47b43728a3082eb0b142d6404b809605d40c3800d208d061e00f81750096003445b905682eb012c13c801f09261ed40b7c00d202105660048fae81eb006400f922900f623f2025c04b003245aa025c0f5003e00648fa91e902ee006480e804b0e4103d607a814f8032458a07ac52b017b006400f916e814f26949804055819a12a407a401f80aa2f8c00f405580aa007c00981a480ab007c34c836526360154053801f0d32033425e918d232a0fb414c40a78032013400f80cd00162b1c1b284bd014e427c945800d2049029e25e8ac720fa12f400f89891f0202f40ac40558032013625e9168803f013400f801923d201548fb807b0999015600c804d003e47a425e920900aa481438a8ac7081e426c0069021099a1ea415a929680ab013400f801923d212f490481c10c620e34903800b1a4a4b0415a8f99081e4a5c810404d80aa013400f841f044a29342864055803e4544053804d003e0614563800d097a05bc0a7915900aa05d409b819d101e455424a915c82eb408c3719026829f42740a9909f092a04dc0a790a082df41c41c6915882cf106c1ef836b0b49029e00f9151009a007c23e915680ab029c02a4153958e00347f0414f833a059a0a6c7b10e52098a026c01f0099029e3c683e90d2a4b54553825d0ec20a5c41081df0d8a12cc28885f0809b00648a7401f803e029c0a6804d029e0124526807b00163f2c4488f58829b007c03d80a71352029c00f8019029a40b40a9884d1499054e00c80a7003e067c9168363214e39441f4922e829b01ec0048fa6814f007c026814f029a0124526807b0016029c0f087ab057d029e03d8049149a002c0b780a71f062efc0a940a789262eec25c80a682df3d744488fd482a712f44308fd8829b002c03d819f009229340a68ac71eb905360248a4d033e01ec00581531a4a103c1a88f83177e05320a9c69500f6124c2428bbb0972029c7ae8fd3084207e2053cd250b9a1bba026c01f06c6006415b814f0312054c02680a682a70d8c00c83e921ba14048b4414f803e006403d8388814f459c04cc0db22d901360f0899b05d6268a01cc1d902fd007e0269171030a007c01c809900aa013400c80a702a605bc4c49125029e448a0b7c989223d029e0c2801f0072026402a804d014e45cc005817502de091c6ca917a82eb3efc7de814f84e24a9c15d814e813301348b886950072026496a8aa704ba1d8414b81df0d8a12242f887910a26208204cc04d003202640ba89892246121425e912082eb26248874099809a00e4065818d158e05d46ea87a90132061c12b8157037905d606590bd1776002c25c81751ead06f61648abb015d06ee51f8164831b013411741878196026446982ae82eb02644698aac82df032c04c41658d2a111a04cc18303be21b4027c1271521013601c801f009e013404c82470c1221841218241001a0af4160826123221c541cb8165033a04dc8074165831a39742f585e903ce1ebc221837b10d639f458040998c1206040ce8989031e063472e826104e2464438a8397196615fc2f585e90a12110c1bd885f10c64b5c9b684d501321c4202ac691154e09743b082970d8a12b43c4855a809f00e400f8695009e0594123825d04a6262402a86cd0c0618240c7818d1cba203c12f8261231a1c541cb8cb30afe17ac2f484b90dfa1424331844306f61be442f88630f224b5c9b682c909aa1a943884165803e06040ce818310da063c72e880f04be46341cb8cb30bd6002c25c86fd0df21e4416487a9001a3d12027c6950072007c00c816504ba094c0278055833a05fc164879100aa0a4a0b2c01903020674027403980724b540e78165154e06741178e5d22ee181434891750c324a1c43881ca82cb00e400f816482cf063c12f83490972) (q (ReplayFast.packedGroup 6 0x1bfc0a5425583d6028434e860306c64c84113819b04be09540f9886d1c86247212ac62f0ca2052e0a58f6283b7065c18f821103b605fa113c1b11bb628dc156831f04a908960f58f570222002485281f31fc9079e0048fe681f70e7c2f440a1837208140cb80a103ce07ac0f0871c814306c40ce81e72612089c05080fb03d618040c192d50b6641fc331825b008a0894307425b84b62ebc2f490bf0a6a42c212dd0b72152419c86785350425089607d92d5040a1a6c141819a83cf028407d817483734c24164822482eb07ac09886c3261216ac3bf81ef040a066c226828306461a0434d81b9094e1df41eb8b58814318040508d770b564c141d981ad0a2e07bc1d180b3040a11a412640a18efe18040508c33002603ec0f38175033608fc34d82830fe908fe4db81e783d61c720ddc9b5071d061e34d805f07fe0bbc0ef82c902da069c99a879b040a0caa0bac13703c221b430080a103d60814360825b10de16cc1fe859f102103ee11a80fb20ed04366bb84870b5503ee07d823101f6292483f819f0efe07ac48e84a3216242a446a822f20c103ee07d823502ea04343bf81eb030e044485840fb8c021dfc3298c3303a221fc16480af02fe09640dd80fa830f061c7aa84951eb5061e1318ba882eb04340f5877f06c202940ba90a1213a0d7c7a94175810604340f593091c6641fc1b080a503e61dfc31a8725030e052c0ba418783e6061c317418b80123fa20c3c4c7174a23541138f4c821b020c0f5877f0c6a42d484c90b7047e0d84719818720fe235411790628107180c0c5808326420d840f5823e810707ac0c590b5010642940f98fe500123d5a041c36704f208fc1838a89021a091c041907e83170a2c1478291031604440d78137001a3fb20c5c2790a1504363488761031606bc54483450aaa079c08642798912124c13c4291a1960a4486183970426419414981af02210a4e0bf81cf03e2151c0e44291860e0442147c28f0522429c865877f03e6430c3c185e11eb20a5c8324291852242c40f986b120d60a4c7b18297835e11fa149c1f302950a463bf84c7052242a4453907f174a29f47aa825f00450a461b7828fa18e434c147873b21590a3e24a877f21990a2e301932106c21dfc0f5828b022242b2145c36107a608541478f5504c60a2a147c36107a6085429a828b8832241a13cc29720fd09c6139870b0a1509b68388235146a420a131c399073e42a2130c23500a907ce4368137061a100c0f081f30955095610886850bed094e2458294849f116461f423f9eae002c8524235802641d4080c23f046a04045f181eb0eba42b40058f5e820304045338be3215a08fe066931e820308d43bf8699046a2f8c5338101037e4332080c0130bb61c546598419022204040d7861a846b033400a801321121a645f184d7211d08c66bb83b3076216ac0d6851703de02cc3cb8205074606e2113ca93044e0832117ca93041a0d2c113c1ef0e1d08366198a93015e09f4106422583de05fa106ca930d820662105c5a5212d08060d5817e83f3081451b87fe837706b40dd414d836205320f8c3f105020b220f7c6c1059231920f3c2d90045074698482c90305053613187df0299009e01384910c0235dc98283b3186602cc4a98469040a0b244d080ae82e706c40c08361130605cc13187df0d661ca20e6c2d50301043e2ba810e838b4acc33691ce8383175c1a1831f064a0c9c0de80970daa1bec38c88f2837f033426b418da03a47b405e91f48317062c0c641bd863e18a20d2c1d9157608320c6c2c9134206f20c5c1bf04a9061e85f83e9217504b60f086b7025905d647a8f6480cb00ec0324171833a21e20b7cb69208905a641a86070315057e37f926882a70b9433c414f83061f840c0404b8096139209fc4db1e7904b62dd83eb02e104a618c8086824342a48578d352161040683484d121a503d610484310f3e197a043c0af03b22aea041c55f0d55020604381c3052a0f2c387832d0069010e8bd83e922ed009e1ff84af1631007e5f19244802b020400a8019004e004c8b0401580320054040914e802b006400f808100861ea40138989158e020c86e80cd06ca00540034083803241ca040c083004e0204066836525160892040c083004e03d4066806f06ca04a200ac121030a020412f828b031e055c0ce83af002a204a040caad055e12e40408385072a30fa07ac08302a502c609680b0810703d40418027019a0d94945810081eb007c0138083008603341b2928b256a04841aa819d01e9020e041813f003e009c04180430242009c009820a8107020c4c485608107010c0138127029e02c400f812106ca4ad40668013003212f404184df033a063c697825f1136138a058c0cd0b7e1272041c12703860a540b4870f0106078c058800d2015053e23f819d0386009c563818f04be09c455684b909da32cc867412186ba11ac27685910ec504064c48ac720b503d60c78ac704e24202021c0190086453c021866e817b168c08040b184020b443e88313081e2212021c019030a009c02188ef0242004c4c480bd2226443c7b59119059e172c942911b0162445a05ec02706ca02f40c480f4808700640908043024202f40138365003e00640c486e5003207340e59001039e07548b3928103ca17f48b44121804e0d9405e80f50312048209fc0270026) (ReplayFast.packedGroup 6 0x245c1b4913c800707ac00a806520de0d8c1b0800300e210d4060845300d207848a2913d098644fa038c36300ca08541b2803300a213f40f5801503ae236c837824f068a43642eb85d50b7216342cc892b0b1204a418b88eb0cb623e403880f1114222fc0158029026e2a9c3ad89e280cb0d8c019836503d6005402881d709fa093c2eb85d500ca0c9c18c8097010e163412d408786c600cc1b281eb002a01440eb84fd21b202d412781db11f2019419288db01e222fc10480970e060c64193800308661494229856d01be15040564065816a093c0ed806f06c600cc1b281eb002a01440eb84fd000600fc0089297012a23ac0ad80930c6a05842e3843280a300cc02880d500a202d412781db0066175c1b1800304120c9c0e080970df6070c381813b19890146127836503d6005401985d50bae0d8c837805102520c9c0de831f0df620d435f851d093216bc3a485890b26240c440892080a300541b281eb20de093c1b180510f361e4410a8227042e2a1c490405183d60054127805120de00cc86c836300ca089c0d485c9047d019600a836503d6093c2ea85d706c6198432d8457086a11a42c686fb062e1d242c4914d12060b1489d405186ca175c2ea80510f36198403285930b1a1bec47683170b1101468378363042a0142032d06f06c61754032821500eb221c21a406586c617543308051844e23a2019c24f00a200540f5801106020194019832506420ca4556906f01de0d941b185d5107e04242a486610a0614741138923124a23dc45e86d100e900ce0288365000a0d8c0aa8087006600540f5805100ca029c15740ad86ca0d842eb85d50e92162448189291232242c1b486e4814f41bc1a080ef06c6175412883170cc2029c11381a904c623a446c8925120208fc5198150810f0144032883f075d00ce00a836503d60144032906f000a175c1b185d50066046c18f8323062e021c10a865b08ae10d42c6858911da237403888a2810f0d8c2ea8661015900ce02880870256146c0194087907e00541b281eb20de175c1b185d50b4e13dc2c580870b1204a423480ad844e23a444f807111b1021e49088dd00e6228a032c005016a055c0ed811b044a147c0894051800602b405a80510342076404380650305014605680b50006014404a8157049d01460568097016a07ac02881a503b60aba0d2c1eb0349025e05a8003252e025c192824e815b00540f5836320de07140568215041e089c0d488e9047e0cec0fb91e4815b0864056824f83b2319404340ad8bae1754142879b0df602b4330421983d61c040438325043107162eb85d5038a1e341308129049e1d22130c1c50f1a0d8c2ea8261087e19841d6833d086a0bc42348773010d071600a81eb20de17542eb8363042a083c0538227038a23a4296823f0e2a0ba40e18039050a1e4418d82ae825307ac3808128849f14b40f5824f038a09843808325010d071600a906f06c60712127c52d03d600548378363049e09840e2426386c646ac20d91b303ee23a2130c3630baa1e3421f86610b1a10d2127c1eb0e02021c10cc285055d05561918155023604ac2d3415586520c8c08940ad86c613cc50a824f0869024e1b2836309fa075c45088f9043202b418588470f9501461b18003064a0144049859b02aa125c21a4161816a0d940f585d706c6000c2ea9297012a1c0c2cd84f901aa058443a854103ae096e3a48a87125508fe0fb91ce844f106c21091ce814f083c1b1821520de0d841a680a711d108961b2800506c6000c04b811b0b2613da10bc365043d03561b285d706c6000c05a80d5012a076c0b084dc80cb0bd403241db80060c7c190809483530d941b182150b6223a20c5c819049a26f42cc84388297168422492fd111d04ce0d78577193504862e3871f0bb9045e3f98f8f0351023623b8b390721020e08b808d01060892046c08d04c241fa08bc08d20fe02ac11f40cf8bfe204421c85b711121fca055ca49026102861f782ed0555020e046907f136e0284046907f01560df404181310e3902ae0468c8b20fd02360f58121046a023405080ab1ebe3d947a982c5019e3d340998f6304861a5c123886d080e1c72067c121046a1a743bf80ab1eb63d940508f5f011a0df418280cf1ec61ddc37f85f50dae097c25c811b022e062c18985c507a63d5429a8d0a815704841b2814b019e02ac0f98216831707cc1b280cf042d02ae046877f04c6048411a838302960c141be80a101561f9438e8137033a096a0a5c08d0efe0484050818b04c60e0c1c284b9044e048411a877f011a084c1be80a101561f940a586970e3a21b409b8247033a109c120418b846a07cc0ed8227031614143ae814a844f419c3c1906883b700247f04121811a0df4050808303d604843bf81f303b6431c26c8f5883b71fac19f412183d60234050871d03c2174408890ad1eaa1e0c854408d8d3a089c050822503b608e409081eb037617fc2d5808d10da1c720edc1b103b5023604681790c65076e0ed8198837706ec36d85930b6e1fca113c2270449096e260814a84ab16ac0d581ad1aee178c0fd83b10cd20b242e9885104220ffc456860c844f0484009822721461fac84d422783e607ac21e833e829728d486b412181421a7430183632642089c11c81eb022209540f293030d3a18b40c1874b048e048435481f30c5e))) (q (ReplayFast.packedGroup 6 0x183430f81e516ae40fa095c077004a0334024841f008e001491483e9141e489c46a922480ef01242d581ad18660094066841f0e4a0b14086812b001204d49138077205504d63f5804880ef01dc3fa412b809207ac012841f0fd63e92086c0cd17ce011a084d14911aa4742039c049004a107c039922102121fac93041098092107c0129221019a011c00283e91c66497c46a925c80e70054012913f0c02011c07780050b5606b40398a0f065e05a40128049083e011c91489d3244d01ce002804908ce260c01280cd083e011c086869b00e6120446a922680e7011c077810900e5043600283e90b5606b40dc807781520a0c102879b00e20caa012c12b00ee0434012412b821a012401b841f03d604ac8b28047009213245d2412b8092047620f8f7680ef012420f810d227900de01b8049008e1ac43bf8015071600de00a8049083e1dfc89e4025819a011c1378191031e06740f2804700921324066826f083e00041c285c90c4203f41ca840f028e01dc08e8025013a00dc7aa40cd819a455402380490efe04ac6c286b100cd0336066812b8092119c110410d808e1ac402440cd8092033408641139aee0ec42d581ab035a011c077815900be044a086c0d922a201243f5915f0256455c0cf884122ba04348ad412b809200144a380f10941036600a913a819b1ac40234049819a0122032c68b070901260248015109d01263bf8831009245c440e815b00ca011c109918680cb1dfc09a9309008e03bc0b4856f00ca012400281eb01b2032c12f8283087a269c1f48241048e3dec00482cd02dd036621e80d88197011c07780ca81b31a544d34065808e03bc09a930902d200040ad800524161304906806516b2287c0c181cf163a07ac7cc819b0d4205d2032c13503d6011c077930902d201243bf92fd00ca2c64095845b028a095c0a983d702fe08040b686c10a36066c19386f880cb04d40f58f99000201241b980d90a4201940bac009204105a62ba889882b70e541cf813516b200140008a1f15123dea098c841026104d60f5811122c501260ad8049026a21320adc1eb026a04448f441578d2a225c0b4813b863a1a2209ac1350b7a16ac0d6877f02b21c8c0d5819d1aee0ec40f5837d008e03bc02f811302ae056c13d831d0c761be4141816d0c3e095c09d81830012073c82188792089056e2d581eb008e03bc09a814b02b605a451186c082d312c412b812a82b716d409a8d770762017c11b84b103ce2c6400483e50672411202fc5ab035607ac02380ef0296017c258812b04ae08ec3604159808e03bc0964135808e03bc09a920d00920564919413583d61dfc023815b02ea05a40bc91e9246209cc09a841c82f31dfc02485ab240a482c0ce83a5098105d67cc80491f4d05a60f5815b008e03bc3bf81170b7e209c248808d02c2097496a80ed0d8e1b2c17e822d0d2207843b84161a5fa147c1c8415b808e03bc0acc12d02b21dfc41841598b2a16ac0ce8d77072a13044ba41579f6a3f0c7e380f11f8905160bc81990666065a065c46302d21bda023c0cb008d04ee82080091f8502b68d080f12325028e1a9834b03c61eca023c047028a4372023c0a3003202b43a7813b008e036c4a441558c0a081c0fc860c808f011c09d414f94460b3209dc13b029e28d4896414f8fd643b209dd1030fd64432023c8530d2a04ec00283e90b5606ac0d68d77025a07ec3bf8087076207ac0a7819b12ca118c1088289000213a4023414f8d2a16ac0d581ad1aee04b40fd88970efe021c1d880a103d600141f480ad0002215c3fa82570206053c0e3882303161d0a09dc00507d21cdc3bf813b16d2447a09dca1d0f0627ca096c1eb06b20f9c294844882571cc458c40a19aee0ec41d98269014104a646b83be822716f43bf82391aee001405281fb02520ffc13d80b302261e7412a41299aee07ec00280a516320bbc31581df0ba6225a089c27b063a095414186f8815b02b4089411b9446020a089c0c700323fc400489f2815b046c5f1812b06fa044c08d8015000a0fa4039812920b901ce30081b9040a1e5405c9315015a066c21a8521062e1634039412b8236005400283e921b21dfc50785ab033a06b40f78231017228bc891911f0cc62eba094d0f30ce243f208dc113023605d4013c005130616ac0d68c330026009c0c341138002044c2dd811b03d62f343ac8207035a1134163809500e207ba08dc01521fe1fac42d4113802a4364084c00507d200040f58bcd040e06b4306807101720b8c16380948147000405140f19aee152c2d540df89820d7c1ca8d7721bd035600a913c80f701ec7b940c18d623da205ac12d03e502b634080b8814f202c0dc409782222334044823d163a1942049c77f265a060c11c8247040a2d7c0cd408982b240ca043c6950506068a03ad1ff240213048fc40738c461d0a038c3410642069a034c7df0bed019e00a91aa80cb0fec044806680c316fc2b4821c80a34c4c97d4033831241ba015c48916b20e5412386a3039900a6114837480074a2c3d4801506ca07ac1b185d50066093c02884fd03ae0194837800306220c9401482150b3601d2014c3630baa247c3308226800700541b281eb00ca41bc1b1803300a2075c27e824f21b20d8446d8003123e01dc03988eb11420c7c47c80f1117e00ac0148909030205fc0708061124e) (q (ReplayFast.packedGroup 6 0x1a5c7c84121946a453434c81bf054a4704837800d0006406a08dc11b002a045a08eca352299046e00580d4821f06cc80d410d821a128c0874117946a299c8a6410f821e4372089c1b10d5d043e5d58a6708a1043600a90d882134a742538381161a035a082c25d086d03c65f1805480cf004c03340ed80264262067c013019d03ae13e8281015d033e06785c7022d03a62dc89e280d301a40d882d708c20484151406980d21f7c23085dc805300a4087406188360a9469284d308361a641ef92b310f61c541f2852d097220048a18557228900060008060811f000404740e780020e6a072c00104e1013e000804e8097000402540d780020872068c0010669033600092fe818f000409140b980021922056c0010cd502ae0008370801f000400740a180021d5204bc001020902560009300812700040ae408d80024a2a001c0010005021e00080e8810b0004073407780020392039c00101d5001e000800680e31ddc3974069835a01a2035d01507ea473202fc1c306aa4ad202ec16125f501261a18086805304c40144047868601c201bc0130c35009e0008b3e804b00049bf4005949a000600080150092107c013913c800300540138049004a01ec3f58047006e01ac0028001228a45341f491470012394403b8ffd20de287c1e04047802a009c024803713b21fac8a64037806e0054013914a806f0054013806b019a012402388d5229209cc265841f074e043436f80d1048211b437e8691048e1224365818308e20b0c3968b19238d009e02f806b019a012402388d5010a011c077805d0092009409680730b5606ac01b8093004e1a341db840f078d021603580cd0092011c46a80ef00ba00940968085233a03c48cb80c70012403202fc05f03d63e14046805d004a017c035919f01e2466400480c7201d02360468093804a01746bb83b1008e03bc02f80730c1a00dc05c82310f890236024805f00ba1fac8d3405d808e03bc012805f00e618340cd804908ce07ac01b81170b8e16ac1908001011a025408181ad02c2209c049818300ba03b2049c0730336097c050408d8092119c01281eb008e03bc02f8037022e171c067804701de0094024846703d616ac0d6805f006e045c0b080730c1a06ac046868d017202b2046c0250092119c02380ef03d6017c01b8117104e024c0468183039e21b404b408d8306011c077802500be01cc306819b064616ac0d68037011a1f8c365850f0c4a196a049c04908ce00940a2804701de07ac2d581ad00be00dc08b81610b8e16fc039860d03360c8c0d580cd0002035c34f80ad08121814049850e8143091c12080cc80e700942d580ab021203e412b86c1040a097411580a1064e00040028a1f16322c4c3a18072821316ac07c82570d82080c00081eb01ae05140d5869f071102ae07c805f009201ac066841f008e02ac12e916d11aa45aa055c0ab040606e2055c04903e6009402f806b019a011c05580850012403446a900e81f312fc0c1408580be01240f5806b019a011c077812d1f0a23547c1405f80be03e40cd405f810a16ac0d5816d04b2017a07cc1e519a60212079cfad001240c202fc183010a1a3c02f80250b5606ac0f5803702da0bec1e486c5104e1ba43f940cb82360742042c05f004a011c07781eb029600dc002808507d20f64056c0250092107c233804701de087c54586e5015214fc53f8b4b01e611c2042c05f0092107c042916900be01242d581ab035a00dc066841f001240043fa8087144645bc09c9072810b017c02481eb0239017e012804701de07ac0a585ab035606b46bb81590b7a0ec40fd805f0226055c039c025006e01cc09a80ac80e700940248129233501ae04281eb006e3df403980372322012401b841f22ca009402480850012032c2d581ab035a00dc0008d770fd605642de81f503f6464c34a80870276225c0ec8401028601aa065c037200d021600a8037228501ce00a8037228607ac01b8f7d00e6021401b80490002464c4a3918b05c600248034085806e012420f916480e701244e98046804b0094039803722e501ce0668049008e032c46a802522f201cc04280470212005401280ef108204b48e640d1808e012426580cd01a211b2039c085019a012402380cb11aa09cc265810900e600941d3846d04821bf4244824700ee03e493140cb81960216012808522f9032e039802522ee0094065812b13b245d2095c02522f5032e012917b019a042403b82470482097c3328015004a1a5489f80490212119c2d58999019504260128049083e458207cc6910d8d021603980250092107c07c8135244604249108049083e009423380cd008e25f44f28139244e091c0428a2303a1042603980250092107c09a922308ce03e4066804712fa489c4f28139066e091c042814f205503e600a80250092107c3f591ba80ef060c0c081cf02e101ce00a80250092107c03991bb00ee1fac8e94077804a0054024841f00e646ec0668047000a0fa4719810880e701242d5803700e61824095845d00ee18d4066804702aa054c2658273074e1b7c086846d04820a7c2448b1901f211c41f28bc102d505560aa8047025601dc01280ef000a0fa4096926882ab01242d5803700e61824095845d00ee00940668047000a23540a983e922f9054e02385ab035a07ac6198609004a03bc93580b902aa) (ReplayFast.packedGroup 6 0x45348f1839501a61192041c01923c102068ac8081003e005c39e9195233e0cdc01091a0810301c4805802725ba41f2038c03722d100ae01586a680b7108c3af83870cca18fc1ca86cf06ee179c1f2819d2192099201bc081006e0eea022c74d058a01c201bc00d010200dc34c8045030a07ac1ab4045802a404c80d914d0272011201bc08100b6003401b8083002a404a041c083002a406a041c7d7002a011201bc08100b6003401b8587204900de1b38017022206bc01b408180b6133c261858720f9016e00f918b0946005400f888d23c10116029906e807f025c97d401f802600fc00f9150807f016c00f8013101a2eaa00fc045002e00fc00f80a70105007e00f8045007e020402d808910da091c37282428113005c39e81eb00b6022411780f2811302240048139206d02267d8821b1f650206251803f807e011600a913b03d6044400f804523de016c0408ddb04be022434b81be811306c48f791f307ba1b6437e81970bee079407f4081803e47ac00f804523de07ac3c18f94808b007c02d80130c0210ac02281eb23e247cc7ca814d23d6156428286ff098244042f2819d041a198c0ef817c80d300648a4401f80d207ac00f406980b601a43bf801e80d316ec00984a7253a145c5ac83f9098a02e200fc019003e44ea02fc5b90c8d014e00a8365011a00fc7fe91450826451a01fc015003f016c08e401d802a00743bf801f002e0d9402f8f72803b00743bf801706ca02341ab81c304a602c4409914d079a0ae200fc00b003b1dfc00b8365002a0074003801f011a020489e401f852a070c029401d803a1dfc00a801f0cae41ba01cc42303ee0d6c1c1401f8efe00547b9801506ca0234004810e803b1dfc06a4017822e1dfc08b80170d2e01a40098407003a04440d781331802066443f814504ae007a00ec01d002e1a5c2039164803b007400b8697022e01a4078860f006b013498480318d8200e200fc16d04a200c401a809701ba0f3a00ec01d002e0d9408b812100d202340f581110eba41cc8b48423191a3eac3ea8fac803b043408b8365024201a4046808303e6005c0f5869726360114088801d013e007c923841b03ee01f200fc06910da091c4f2401d9f6604e47d6401b840a1fd200bc11703d60d9408b812100d202340868111002e07cc43681370106091c0d885df1f6248e420d8c8c802f045c088812100d200fc086801709a209cc0a7838501fa006c14e85150f761f640924017822e04441b2812100d2023400b8fb125ba3d8a00bc11702220d940908069011a007c1ca839f0036005c00e80891e2a48e2044c1b1018617742ce893c803f045c08880890ba2042408b80690ba2073c0d88365011a42c43578d75003e492a044c11701121a4c2488093020902261b2812100d2023404485a50201022608b811100d2022c044929c811701a400983d3247e492492582c505421d34054876b197502261fd927b0026129c158840b16b101a608b8121021a004c0528069025602dc09a8111022a022434c80a3033a06ac09f813b20b241347a4904f20aa4a74253874d05ce0b144f2839f01f600ac12482f70f722714397826b0496022c1c1413b89a209cc09d814388ea084a09fc0a500d2045c090812b016e04d408a86990026043408880890012129c5ac839504263f7419b8fd48147028c0bf81810e1e0bcc6e683451c6d04d60d78e8f1801045608b8121014a01a409580b7021a004c08884070113022446682130a76045409f412b822e04ac096cc0103ca06bc0cc825f0d0d04ae3ae8388822710f447e4069814a045c18380690711029608b8365025602940f5812d0eba044c47e412d822e0484095804506ca1a5c2ec81eb022204b40df87ef1f5904b608b812106ca04ac05281eb00aa04440228009025a41440d99032825b048408b812b008a07ac0888009026a0d9405286970d3a012c0964135a09606cc817412d974a12e473387630ced04ae08b8121021a04ac21583d5022204d4268812d02a6055478a858482773d0c29d8f46826b045c09583d5119a129c984851716b24bf405c412b822e0484086812b060e0444096813b001204d2096c1b102860602095c1170242043409684d10296054c08881551e2a04ac2c24155821a15ac0904153821a04842a18009001a043408b812102963ea429d812b1f5d053e2ef810c82972a240a1c2470bbd04b608b8121025a04d400481eb027723340d98fd8826b40d40d99052825b0034826888d20a504ae473805480d301a40d8875d0ba206040b981b505e50486090812b0026400a095c365011a09b408b812b0026299c09681b1101a3562096c12b14ce004c8be811702560d9404681f3025a299c09a87f7058a35640d68143093604ec34b860f00960b3436081d90f920bd41fd884300d904ee095812d06ca02340f982c51ab21174533813524f604ea0a1c01316b22c641f283fb07c20f5c296851b100104ee00987ef094e0ac45ac845f1e1d04d60098135146a4982034c7f70eba01a209ac013146a3944933412b80264584095812d83d6045a095c111022d04860068120825307f410180ae8243004c090916080d301a42e8412383aa058a090ca67024210f408b4121822e004c0f580091f81045e08b80130237005489f4117802a045c51a8be32299045e08d810d022e04847c681bf0bc2)))) (q (q (ReplayFast.packedGroup 6 0x3ecc46381651f5901461cf80650d2a45ba026c1e903ca334a025c00700f20262008c0110077001c8b1401180061dfc0018011009607ac01285ab13ba0e2401d819d22de45948b681e1037226dc8b58baf0ca2198c10281bb2659012e008803122ca45b426381eb174a3dda008c1eb229e06e4008802f80921b945d54011936e0e22006c24d0061002e008803e8007035400a800b001a00bc018816700063dca021c129032900c60189003023607ac0048f788063001c8b880310086002c8b040318062046c025804d025a3ee2026c11b026e06bc7bc404b823647ec51c8f96808f009c0f940438062009c0f991748063046c02591510236009c1b0804700a21fac984804d22f241d48be9173006239448bb80431526235486f4051808e01441ac8a5507ce15d429483fb07ad014608d804b89464582023c0150efe44fa022c25f18020794343403f802a44ec0f58f74806f18143c68695179a1d6410389c114461fe4360861d03a21da413b874080670d8400c401d840a0072017c00b00f500b601e80cc804712d4098808e8043095c00d401f9aee0ec42ae85ab1446256413d80910d8208cc0a080d680371c1404a40198fd60fa48a640178c0a088a009c04d0b5607d43608237008e004c27882812561004e01385ab1aee00b42ae8025261207ac00781450026035c98e806c8027038c02c8b18801f060c02b8094800f001c0078015002e41bc00992dd227d005e00a8007227a00540038019001e41bc0098061227d003e00a84cf000e006400b8ffd017a003a00bc007003e4512007d2c12299001e003801704fe0a0c0078019003604cc12b81b68037001c00780190e7a1a5c00b827f050600fc0508c33015d005e00380190e7a003c07886970046005c0d881ad0356183c057803f0141005e00c800f032a08140ff87f4801f006400d82071802001c39e80170176006c00c8bcd0362008400380f10d2e012c1038759001e1d8c06386f1006500860038019003e18143c687f8803700645f180070e7a005c00f8021031a006c003873d002e00347f080070d2e0a92010c75d000d006e00f80070e7a005c00991fb203e120c009901f00123e5a003c77f00322f8c0f5801900360834010800704ae00ba010c019009a0832003c0210032006c106870f033a001c25c8013022615f41c28074800f001c7338801003616ac01b81931532038407c40378ba60064619801f006e03a4022401b800e006400f80130036081c54e860d0ffe174c7338ea900be14644f180f509fd006e010801f002e001c009801b240648048ff91fb23f21bfc3a686a90d4e091c2448801010e147c028401b802e004c02a857d0222082a003c01b003230cc02d80070f7e049c222400780b6006c02980670032066c0cb820d04ae0d94003801f007a1c1403b8073020e11e43b180ab0b7200aa033c01900360d94033800680b7016c00d8365000e00643068067840e00f202dc01b0032007c3ff8a930fde005c09a80ba80370064619801f004214e4054805b03d60a842a285b90b1a163c4f1801b0cbd016e00c820d03ba095c09e82fe80a7007c01085390032004c2c580530a8a02a40bd8567041a077412b82fe80a7004c0bd8365000e11cc2c580190a8a00f42b3875902160212022c019003e07e43e940378032066c00f85d30ac61bb428740338032007c22e849f0cbe11541bc402181e2006200ec6c10cce02ba001d06f00063ff200cc0190066008400e80d880671dfc00c402180321dfc010402b8136027401d81028043004c02980150042004c00f8365239a019c00b8e510065008600a801f0026473480a81d507e635440e44019803e00dc0099175003e004c01b80450fee016c8fe925924c6005c00c81850e7a008493292670ffa1bfc01589e4803300648e7405b802600dc08d8013006e01148b9866500b6299c3fb8013002e1cf403481cf02fe060c0ce82470bce27940af926a80d3004c40681ca80b719943fb801323fe299c901874d04ea30a40974045806e004c022805b23f2004c8fe801f23f619941b2808d01da07dc3f2864280b7011401b801f002647ec8f3901f23fa048c8fc4045806e007c0098365008a023402d9221001a40ea02dc0370026016c1b28045011a06140358069004240f419b926680d7004c8b9406980260d9400b808d029240ac0058f3f016206bc26f405b808a005c01b801f002600548e591cf239a46ec33283bd202a01ac0ea8616808b00dc0228015004208d400f80131ca245d2010c017006e007c009925b239e1cf40109264808b00dc009804524ce10f4029c015239d011601b8045058a004c4f28139048e429494081cb001641bc0e78c9b1ead011600f801324c239448604037803e00dc034805b00a61a4c34b8699008a06cc0344055a5ba09b2029c05b00a60a9411a405380a6016c0348037003e101c02a8081008b01c484b907f215642cc02290b081031cf400b801f212e47b43eb91ea80e307dc211848c80b701c4029805b004e007c00980cd03d64a7401784a704ae110405f8b5910020344062407194ce016e01b806906ca023402d91650292400202dc01f22cd014e06c8015006e007c034801701de014c83787e703ee108c03f811902a244f48a2805b228501a603887f7010201a400f80710102020c00a91dd002a129c533875d16b2) (q (ReplayFast.packedGroup 5 0x18f431b81c91926179a00dc007002a00041e18a868027000400a83e500260f0c0bb914c80270f94007400d80160032007c01500023a64007906f00230014425400f80020f7c00a8421228d002e001800b0e76000400a914a8017001c00a8009a28200060008a55096a4b5412e802300c601ca000c009261200040cd81e5001e04a2004c009001600c496e9070801303343bf930900020024018819b002607940e481cf0306095c094803c80171dfc009802c8013001c3bf8009004e011c01a92dd146a41ec84180db00924202004c011261200040058b69201641f40048f81035e1dec021400b8002002c0fb8423070e35d403e807f0972073c0a3818303da4ac41238241007203dc0208f3480234c24000819b03ca0074007c1c904ae2e9a005d309000207ac0cd81e50392073c0c18257003a1602000c361001e02341f88001050e2a740b681eb0042002c007800100de097c72180ca80170d84007808d00020a1c0f58037003e00c2000c361001e023401180070efe0004005803103d616ac0ce80111ece43a487090eb01be438a008cd77001e07ac2d58193153a0d84046842901921f041d982cb085a03ac12b8141046601ca005c00f06c20234005803f00123ffa005c25f048a01141b0800f0efe0004046825f16be091c0c1800b03e2004400480071f063dec7c288451ef9004600384152012036c807400b9ece00247f8400184be00045448e43001500060008361001e02341f880ef051a0d0412f804f048e090401886b1005d0006000800f07e203bc14683211be607ac6bb85ab03a60ecc0158517059500061b0800f011a0fc4077828d06420d141a08df304be04d40f1818302fe091c2b980110062074c00d802b085a0b2c08f80ad000100460778241006d003e007877f0026003c01e8024801f07ac007803100220a1c1408035005e1cec4894011801e00c40088283006a00de01780c100121ac47fa402f800e05d47cc4011800e003c018825f073a3e64906910309a2050a007d30916be091c54480cd005a0b34140800e8007000c2518010803716fc41380b88023000c008914f130e001c096804b007600dc01880252612017400d80e7048e095c0a282410402097c057819b0406081401780ce80374b5412e807700ae006a017c0072612039c12b8145040200bc0574037946a459486e84c901ca284c5288ba51f5a3d547d880371f65012e096804d0efe00ec02592372472251c21e923a809700ec02680510b86014c02a80310096459a02ac39f175245b2029c2c522dd014647d843d1f6501363bf873300f207a4143819d035e06b401881e5009a10f48b280511f56) (ReplayFast.packedGroup 3 0xd84005801900060004003801525ba1ac48378e2916d243e2006c0070006000400a800b006600340188b69228d00366c280028013000c000801505b5001e00380150012000a005c003000200a40018001001600c400a800d1d36450c00a800122920ddc1ca8b190912452c64b89910981003600180cd07ca2e3c001800b006200342e983e5001e001c1c78395049a12e46c283e5002a00048a483e10022453429b91db17424752008c38f0022093428d8d9b1b0a00f400080b50802005c05940118002005474c8010801b001c001800b006236141f280150002452400684b90026476c8ea83e107be1bfc36b801b23ae))) (q (ReplayFast.packedGroup 2 0x24007c011229900260018001002a002c1b083e9228d001e00480070006000400a800b0fd6453434a8603199a38fc5d5852d07ca0aec3a3837713761d9c3c782668013000c00080d8800b00540018001001e00c4002906f001602d400383610fd645341f480088023000c3f58006801f001c0018001002a) (q (ReplayFast.packedGroup 1 0x160018001000a005429e4007800e000c000801500160d8400483e9001d0026002800d0006000400a914522863ff40a49146800f000c0008015000e) (ReplayFast.packedGroup 0 0x50006001c74c8000800f00c400380050006000600080151ee5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40769 : (runProg 6 (evenMask 217) (s40769,get4 s40769 0) p40769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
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
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s40769 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3530,(R (R Z6936 u13 13) u77 77),(R u65 Z28 65)⟩,⟨Z1184,Z4927,(R Z7703 u89 89),Z1184⟩,⟨Z1968,Z5480,Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6133,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,Z3878,(R (R Z7080 u13 13) u77 77),Z328⟩,⟨Z1403,Z5009,Z1403,Z1403⟩,⟨Z2131,Z5642,Z2131,Z2131⟩,⟨Z2869,(R (R Z6344 u13 13) u77 77),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4524,(R Z7343 u89 89),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1572,Z5156,Z1572,Z1572⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨Z3055,Z6637,Z3055,Z3055⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4783,(R (R Z7469 u13 13) u77 77),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5307,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2407 48),Z5934,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3229,(R (R Z6789 u13 13) u77 77),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z159,Z3620,(R Z6985 u89 89),Z159⟩,⟨(R u32 Z1216 32),Z4943,Z7736,(R u32 Z1216 32)⟩,⟨(R u37 Z1993 37),Z5537,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2770,(R (R Z6236 u13 13) u77 77),Z2770,Z2770⟩⟩,⟨⟨Z354,Z4028,(R Z7126 u89 89),Z354⟩,⟨(R u32 Z1430 32),Z5028,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2168,Z5679,Z2168,Z2168⟩,⟨Z2959,Z6433,Z2959,Z2959⟩⟩,⟨⟨(R Z588 u10 10),Z4632,Z7366,(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),Z5218,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z5807,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,Z6684,Z3103,Z3103⟩⟩,⟨⟨Z999,Z4851,(R (R Z7485 u13 13) u77 77),Z999⟩,⟨Z1830,Z5353,Z1830,Z1830⟩,⟨(R u48 Z2458 48),Z5992,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3258,(R Z6837 u89 89),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3718,Z7016,(R u2 Z259 2)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z4969,Z7762,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2035 48),Z5560,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z6298 u13 13) u77 77),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z392,Z4104,Z7144,Z392⟩,⟨(R u21 Z1477 21),Z5049,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2197,Z5722,Z2197,Z2197⟩,⟨Z2991,(R Z6524 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z716 74),Z4737,(R (R Z7416 u13 13) u77 77),(R u74 Z716 74)⟩,⟨(R u96 Z1643 96),Z5254,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5836,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3153,Z6724,Z3153,Z3153⟩⟩,⟨⟨(R u82 Z1030 82),Z4882,Z7593,(R u82 Z1030 82)⟩,⟨Z1854,Z5379,Z1854,Z1854⟩,⟨(R u112 Z2478 112),Z6029,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3334,Z6855,Z3334,Z3334⟩⟩⟩,⟨⟨⟨Z289,Z3827,Z7058,Z289⟩,⟨Z1362,Z4988,Z7790,Z1362⟩,⟨(R u112 Z2073 112),Z5597,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2839 u115 115),(R (R Z6324 u13 13) u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u74 Z501 74),Z4248,(R (R Z7300 u13 13) u77 77),(R u74 Z501 74)⟩,⟨(R u32 Z1531 32),Z5067,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2225,Z5749,Z2225,Z2225⟩,⟨Z3026,Z6560,Z3026,Z3026⟩⟩,⟨⟨(R Z773 u77 77),Z4763,(R (R Z7444 u13 13) u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5276,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2375 112),Z5860,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3189,Z6745,Z3189,Z3189⟩⟩,⟨⟨(R u82 Z1140 82),Z4907,Z7623,(R u82 Z1140 82)⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z5416,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2647,Z6086,Z2647,Z2647⟩,⟨Z3439,(R Z6890 u89 89),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3543,(R (R Z6941 u13 13) u77 77),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1194,Z4931,(R Z7714 u89 89),Z1194⟩,⟨(R Z1972 u101 101),Z5498,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2734,Z6146,Z2734,Z2734⟩⟩,⟨⟨Z335,Z3882,Z7098,Z335⟩,⟨(R Z1407 u89 89),Z5013,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2136,Z5651,Z2136,Z2136⟩,⟨Z2890,(R (R Z6348 u13 13) u77 77),Z2890,Z2890⟩⟩,⟨⟨Z545,Z4568,(R Z7349 u89 89),Z545⟩,⟨(R u32 Z1576 32),Z5189,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2248 48),Z5786,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3066,Z6644,Z3066,Z3066⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z4808,(R (R Z7473 u13 13) u77 77),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1796,Z5311,Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z5950,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3235,(R Z6807 u89 89),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z184,Z3658,(R Z6990 u89 89),Z184⟩,⟨(R u96 Z1229 96),Z4947,Z7740,(R u96 Z1229 96)⟩,⟨Z2010,Z5543,Z2010,Z2010⟩,⟨Z2780,(R Z6252 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z366,Z4052,Z7131,Z366⟩,⟨(R u96 Z1444 96),Z5032,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2172 74),Z5697,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6440,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z594 74),Z4656,Z7379,(R u74 Z594 74)⟩,⟨(R u96 Z1608 96),Z5225,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z5812,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z6696,Z3109,Z3109⟩⟩,⟨⟨(R Z1015 u18 18),Z4858,(R Z7578 u89 89),(R Z1015 u18 18)⟩,⟨Z1839,Z5360,Z1839,Z1839⟩,⟨(R u48 Z2463 48),Z5996,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3264,Z6842,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3735,Z7021,(R u2 Z265 2)⟩,⟨Z1311,Z4973,Z7766,Z1311⟩,⟨(R u48 Z2044 48),Z5565,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2816,(R (R (R Z6308 u13 13) u77 77) u89 89),Z2816,Z2816⟩⟩,⟨⟨Z405,Z4152,Z7155,Z405⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5054,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2204,Z5728,Z2204,Z2204⟩,⟨(R Z2997 u114 114),Z6533,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z741,Z4743,(R (R Z7420 u13 13) u77 77),Z741⟩,⟨(R u96 Z1647 96),Z5260,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5841,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3157,Z6729,Z3157,Z3157⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4893,Z7598,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1859,Z5389,Z1859,Z1859⟩,⟨(R u112 Z2482 112),(R (R Z6041 u13 13) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3341,Z6866,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3831,Z7064,(R Z296 u66 66)⟩,⟨Z1370,Z4993,Z7795,Z1370⟩,⟨Z2084,Z5612,Z2084,Z2084⟩,⟨Z2844,(R (R Z6328 u13 13) u77 77),Z2844,Z2844⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4392,(R (R Z7304 u13 13) u77 77),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1535 32),Z5071,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,Z5757,Z2229,Z2229⟩,⟨Z3035,Z6568,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4769,(R (R Z7449 u13 13) u77 77),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5284,Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z5864,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3193,(R Z6768 u89 89),Z3193,Z3193⟩⟩,⟨⟨(R u21 Z1151 21),Z4911,(R Z7690 u89 89),(R u21 Z1151 21)⟩,⟨(R u37 Z1927 37),Z5430,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6105,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3455,Z6895,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3589,(R (R Z6945 u13 13) u77 77),Z141⟩,⟨(R Z1198 u85 85),Z4935,(R Z7722 u89 89),(R Z1198 u85 85)⟩,⟨(R u37 Z1978 37),Z5506,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2754,Z6152,Z2754,Z2754⟩⟩,⟨⟨Z342,Z3886,Z7104,Z342⟩,⟨Z1411,Z5017,Z1411,Z1411⟩,⟨Z2142,Z5660,Z2142,Z2142⟩,⟨(R u113 Z2924 113),Z6412,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z557,Z4584,Z7355,Z557⟩,⟨(R u32 Z1580 32),Z5195,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),Z5793,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,Z6658,Z3075,Z3075⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4822,(R (R Z7477 u13 13) u77 77),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5332,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z5960,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3250,Z6816,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3677,Z6997,(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4951,Z7751,(R u96 Z1238 96)⟩,⟨Z2023,Z5547,Z2023,Z2023⟩,⟨(R Z2785 u114 114),Z6272,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z378,Z4068,Z7135,Z378⟩,⟨(R u96 Z1451 96),Z5036,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),Z5705,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2975,(R Z6500 u89 89),Z2975,Z2975⟩⟩,⟨⟨Z671,Z4720,Z7390,Z671⟩,⟨(R u32 Z1629 32),Z5232,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u37 Z2303 37),Z5816,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6712,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 Z1019 82),Z4871,(R Z7583 u89 89),(R u82 Z1019 82)⟩,⟨Z1845,Z5368,Z1845,Z1845⟩,⟨(R u48 Z2469 48),Z6010,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6846,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z275,Z3758,Z7031,Z275⟩,⟨(R (R Z1333 u10 10) u18 18),Z4977,Z7778,(R (R Z1333 u10 10) u18 18)⟩,⟨(R u48 Z2050 48),Z5581,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2827,(R (R Z6312 u13 13) u77 77),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z486 74),Z4188,Z7165,(R u74 Z486 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5058,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2209,Z5738,Z2209,Z2209⟩,⟨Z3006,Z6541,Z3006,Z3006⟩⟩,⟨⟨(R Z747 u13 13),Z4754,(R (R (R Z7435 u13 13) u77 77) u89 89),(R Z747 u13 13)⟩,⟨(R u96 Z1651 96),Z5266,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),Z5849,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3165,Z6735,Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1099 21),Z4899,Z7603,(R u21 Z1099 21)⟩,⟨Z1866,Z5397,Z1866,Z1866⟩,⟨(R u112 Z2487 112),Z6050,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3395,Z6872,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z308,Z3861,(R (R (R Z7071 u13 13) u77 77) u89 89),Z308⟩,⟨Z1375,Z4997,Z7835,Z1375⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5619,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2853,(R (R Z6334 u13 13) u77 77),Z2853,Z2853⟩⟩,⟨⟨Z518,Z4464,Z7323,Z518⟩,⟨(R u96 Z1549 96),Z5093,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2233,Z5764,Z2233,Z2233⟩,⟨Z3044,Z6584,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4774,(R (R Z7454 u13 13) u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5290,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2389 112),Z5868,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3208,Z6777,Z3208,Z3208⟩⟩,⟨⟨(R u21 Z1161 21),Z4916,(R Z7694 u89 89),(R u21 Z1161 21)⟩,⟨(R u37 Z1932 37),Z5459,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2673,(R (R Z6110 u13 13) u77 77),Z2673,Z2673⟩,⟨Z3465,(R (R Z6917 u13 13) u77 77),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z3616,Z6965,(R u2 Z155 2)⟩,⟨(R u32 Z1209 32),Z4939,(R Z7728 u89 89),(R u32 Z1209 32)⟩,⟨(R u37 Z1989 37),Z5528,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6160,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z349 u67 67),Z4008,(R Z7119 u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z5021,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),Z5666,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2936 113),Z6424,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4604,Z7359,(R Z563 u67 67)⟩,⟨(R u96 Z1600 96),Z5205,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),Z5800,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3081,Z6672,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4838,(R (R Z7481 u13 13) u77 77),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1822,Z5340,Z1822,Z1822⟩,⟨(R u112 Z2435 112),Z5977,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3254,(R Z6832 u89 89),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3688,Z7002,(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),Z4965,Z7757,(R u96 Z1245 96)⟩,⟨(R Z2027 u101 101),Z5554,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2796,Z6286,Z2796,Z2796⟩⟩,⟨⟨Z383,Z4084,Z7140,Z383⟩,⟨(R u96 Z1458 96),Z5042,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z5714,Z2189,Z2189⟩,⟨Z2982,(R Z6516 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R Z695 u13 13),Z4733,Z7397,(R Z695 u13 13)⟩,⟨(R u32 Z1636 32),Z5237,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2318 u13 13),Z5831,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3139,Z6718,Z3139,Z3139⟩⟩,⟨⟨Z1025,Z4878,(R Z7587 u89 89),Z1025⟩,⟨Z1850,Z5374,Z1850,Z1850⟩,⟨(R u112 Z2474 112),Z6016,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6851,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z282,Z3762,Z7036,Z282⟩,⟨(R u82 Z1351 82),Z4982,Z7783,(R u82 Z1351 82)⟩,⟨(R u112 Z2065 112),Z5585,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2834 u115 115),(R (R Z6316 u13 13) u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u74 Z492 74),Z4224,(R (R Z7294 u13 13) u77 77),(R u74 Z492 74)⟩,⟨(R u32 Z1521 32),Z5063,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2217,Z5744,Z2217,Z2217⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6546,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z768,Z4759,(R (R (R Z7440 u13 13) u77 77) u89 89),Z768⟩,⟨(R u96 Z1655 96),Z5270,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z5856,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3176,Z6741,Z3176,Z3176⟩⟩,⟨⟨(R u82 Z1133 82),Z4903,Z7615,(R u82 Z1133 82)⟩,⟨Z1870,Z5411,Z1870,Z1870⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6068,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3433,Z6879,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z3874,(R (R Z7076 u13 13) u77 77),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1380,Z5002,Z1380,Z1380⟩,⟨Z2115,Z5628,Z2115,Z2115⟩,⟨Z2864,(R (R Z6338 u13 13) u77 77),Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4492,Z7328,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1559 96),Z5137,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2237,Z5772,Z2237,Z2237⟩,⟨(R Z3050 u115 115),Z6596,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u82 Z920 82),Z4779,(R (R Z7458 u13 13) u77 77),(R u82 Z920 82)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5303,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2403 48),Z5872,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3223,(R (R Z6784 u13 13) u77 77),Z3223,Z3223⟩⟩,⟨⟨Z1167,Z4923,(R Z7699 u89 89),Z1167⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨(R (R Z2677 u114 114) u115 115),Z6120,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3512,Z6928,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3531,(R (R Z6937 u13 13) u77 77),(R u65 Z30 65)⟩,⟨Z1191,Z4928,(R Z7704 u89 89),Z1191⟩,⟨Z1969,Z5484,Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6134,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z329,Z3879,(R (R Z7081 u13 13) u77 77),Z329⟩,⟨Z1404,Z5010,Z1404,Z1404⟩,⟨Z2133,Z5645,Z2133,Z2133⟩,⟨Z2873,(R (R Z6345 u13 13) u77 77),Z2873,Z2873⟩⟩,⟨⟨Z541,Z4536,(R Z7346 u89 89),Z541⟩,⟨(R u32 Z1573 32),Z5164,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2242,Z5778,Z2242,Z2242⟩,⟨Z3056,Z6638,Z3056,Z3056⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4785,(R (R Z7470 u13 13) u77 77),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5308,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2408 48),Z5938,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3232,(R (R Z6790 u13 13) u77 77),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z160,Z3653,(R Z6986 u89 89),Z160⟩,⟨(R u32 Z1218 32),Z4944,Z7737,(R u32 Z1218 32)⟩,⟨Z1996,Z5538,Z1996,Z1996⟩,⟨Z2774,Z6242,Z2774,Z2774⟩⟩,⟨⟨Z357,Z4032,(R Z7127 u89 89),Z357⟩,⟨(R u32 Z1431 32),Z5029,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2169 74),Z5686,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2962,Z6434,Z2962,Z2962⟩⟩,⟨⟨Z590,Z4640,Z7367,Z590⟩,⟨(R u96 Z1605 96),Z5220,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z5809,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,Z6688,Z3104,Z3104⟩⟩,⟨⟨Z1009,Z4853,(R (R Z7486 u13 13) u77 77),Z1009⟩,⟨Z1832,Z5355,Z1832,Z1832⟩,⟨(R u48 Z2460 48),Z5993,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3260,(R Z6838 u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z261,Z3719,Z7017,Z261⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z4970,Z7763,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2038 48),Z5562,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z6299 u13 13) u77 77),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z401,Z4124,Z7152,Z401⟩,⟨(R u21 Z1481 21),Z5050,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2201,Z5723,Z2201,Z2201⟩,⟨(R Z2993 u114 114),(R Z6526 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z717,Z4739,(R (R Z7417 u13 13) u77 77),Z717⟩,⟨(R u96 Z1644 96),Z5256,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2344 u77 77),Z5837,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3154,Z6725,Z3154,Z3154⟩⟩,⟨⟨(R u82 Z1031 82),Z4883,Z7594,(R u82 Z1031 82)⟩,⟨Z1856,Z5380,Z1856,Z1856⟩,⟨(R u112 Z2479 112),Z6030,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3335,Z6863,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z293,Z3828,Z7059,Z293⟩,⟨Z1363,Z4990,Z7791,Z1363⟩,⟨(R u112 Z2074 112),Z5608,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,(R (R Z6325 u13 13) u77 77),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z4276,(R (R Z7301 u13 13) u77 77),(R u74 Z504 74)⟩,⟨(R u32 Z1532 32),Z5068,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z5750,Z2226,Z2226⟩,⟨Z3029,Z6564,Z3029,Z3029⟩⟩,⟨⟨(R Z774 u77 77),Z4764,(R (R Z7446 u13 13) u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5281,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2376 112),Z5861,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3190,Z6746,Z3190,Z3190⟩⟩,⟨⟨(R Z1145 u85 85),Z4908,Z7628,(R Z1145 u85 85)⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z5417,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2648,Z6088,Z2648,Z2648⟩,⟨Z3451,Z6891,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3564,(R (R Z6942 u13 13) u77 77),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1195 u85 85),Z4932,(R Z7715 u89 89),(R Z1195 u85 85)⟩,⟨(R Z1974 u101 101),Z5501,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2748,Z6148,Z2748,Z2748⟩⟩,⟨⟨Z336,Z3883,Z7100,Z336⟩,⟨(R Z1408 u89 89),Z5014,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2138,Z5652,Z2138,Z2138⟩,⟨Z2891,(R Z6408 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z548,Z4572,(R Z7351 u89 89),Z548⟩,⟨(R u32 Z1577 32),Z5191,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2249 48),Z5787,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3067,Z6648,Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4812,(R (R Z7474 u13 13) u77 77),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1812 u115 115),Z5312,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2428 112),Z5954,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3236,Z6811,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z185,Z3660,Z6992,Z185⟩,⟨(R u96 Z1232 96),Z4948,Z7748,(R u96 Z1232 96)⟩,⟨Z2020,Z5544,Z2020,Z2020⟩,⟨(R Z2781 u114 114),Z6253,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z372,Z4056,Z7132,Z372⟩,⟨(R u96 Z1445 96),Z5033,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2177 74),Z5700,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6444,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z600,Z4676,Z7381,Z600⟩,⟨Z1624,Z5227,Z1624,Z1624⟩,⟨(R u112 Z2287 112),Z5813,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z6700,Z3115,Z3115⟩⟩,⟨⟨(R u82 Z1016 82),Z4860,(R Z7579 u89 89),(R u82 Z1016 82)⟩,⟨Z1840,Z5362,Z1840,Z1840⟩,⟨(R u48 Z2464 48),Z6004,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6843,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3738,Z7023,(R u2 Z266 2)⟩,⟨Z1314,Z4974,Z7768,Z1314⟩,⟨(R u48 Z2045 48),Z5578,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2821,(R (R Z6309 u13 13) u77 77),Z2821,Z2821⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4168,Z7156,(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5055,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2205,Z5730,Z2205,Z2205⟩,⟨(R Z2998 u114 114),Z6534,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z742,Z4746,(R (R Z7421 u13 13) u77 77),Z742⟩,⟨(R u96 Z1648 96),Z5263,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2348,Z5842,Z2348,Z2348⟩,⟨Z3158,Z6730,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z4896,Z7599,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1860,Z5393,Z1860,Z1860⟩,⟨(R u112 Z2483 112),(R (R Z6042 u13 13) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3392,Z6867,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3832,Z7066,(R Z298 u66 66)⟩,⟨Z1372,Z4994,Z7796,Z1372⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5615,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2846,(R (R Z6330 u13 13) u77 77),Z2846,Z2846⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4400,(R (R Z7305 u13 13) u77 77),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1546 96),Z5072,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2230,Z5758,Z2230,Z2230⟩,⟨Z3037,Z6578,Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4770,(R (R Z7450 u13 13) u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u2 Z1725 2),Z5287,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2386 112),Z5865,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3205,Z6769,Z3205,Z3205⟩⟩,⟨⟨(R u21 Z1152 21),Z4912,(R Z7691 u89 89),(R u21 Z1152 21)⟩,⟨(R u37 Z1929 37),Z5442,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6106,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3456,Z6897,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3591,(R Z6960 u89 89),(R u2 Z152 2)⟩,⟨Z1199,Z4936,(R Z7725 u89 89),Z1199⟩,⟨(R u37 Z1980 37),Z5507,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6153,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z346,Z3976,Z7105,Z346⟩,⟨(R Z1412 u89 89),Z5018,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2144,Z5661,Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z6413,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z559 u67 67),Z4588,Z7356,(R Z559 u67 67)⟩,⟨(R u32 Z1581 32),Z5196,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z5794,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3077,Z6660,Z3077,Z3077⟩⟩,⟨⟨Z967,Z4823,(R (R Z7478 u13 13) u77 77),Z967⟩,⟨(R (R Z1817 u67 67) u115 115),Z5336,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z5968,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3251,Z6817,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3680,Z6998,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z4952,Z7752,(R u96 Z1241 96)⟩,⟨(R Z2024 u101 101),Z5548,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2786 u114 114),Z6276,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z4072,Z7136,Z379⟩,⟨(R u96 Z1452 96),Z5037,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2181 74),Z5706,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2976,(R Z6506 u89 89),Z2976,Z2976⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4724,Z7391,(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1630 32),Z5233,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u37 Z2306 37),Z5824,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z6713,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1021,Z4873,(R Z7584 u89 89),Z1021⟩,⟨Z1846,Z5371,Z1846,Z1846⟩,⟨(R u48 Z2471 48),Z6012,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6847,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z276,Z3759,Z7032,Z276⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4978,Z7779,(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u112 Z2058 112),Z5582,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2828,(R (R Z6313 u13 13) u77 77),Z2828,Z2828⟩⟩,⟨⟨(R u74 Z488 74),Z4200,Z7168,(R u74 Z488 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5059,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2211,Z5741,Z2211,Z2211⟩,⟨Z3009,Z6542,Z3009,Z3009⟩⟩,⟨⟨(R Z748 u13 13),Z4756,(R (R (R Z7437 u13 13) u77 77) u89 89),(R Z748 u13 13)⟩,⟨(R u96 Z1652 96),Z5267,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),Z5851,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3167,(R Z6737 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u21 Z1104 21),Z4900,Z7604,(R u21 Z1104 21)⟩,⟨Z1867,Z5403,Z1867,Z1867⟩,⟨(R u113 Z2515 113),(R Z6058 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3397,Z6874,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z309,Z3862,(R (R Z7072 u13 13) u77 77),Z309⟩,⟨Z1376,Z4999,Z7840,Z1376⟩,⟨Z2110,Z5620,Z2110,Z2110⟩,⟨Z2856,(R (R Z6335 u13 13) u77 77),Z2856,Z2856⟩⟩,⟨⟨Z519,Z4468,Z7325,Z519⟩,⟨(R u96 Z1556 96),Z5097,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2234,Z5765,Z2234,Z2234⟩,⟨(R Z3046 u115 115),Z6586,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4775,(R (R Z7455 u13 13) u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z5292,Z1749,Z1749⟩,⟨(R u112 Z2390 112),Z5869,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3210,(R (R Z6780 u13 13) u77 77),Z3210,Z3210⟩⟩,⟨⟨(R u21 Z1162 21),Z4920,(R Z7695 u89 89),(R u21 Z1162 21)⟩,⟨(R u37 Z1934 37),Z5464,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2674,(R (R Z6111 u13 13) u77 77),Z2674,Z2674⟩,⟨Z3467,Z6919,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z3617,Z6967,(R u2 Z156 2)⟩,⟨(R u32 Z1210 32),Z4940,(R Z7731 u89 89),(R u32 Z1210 32)⟩,⟨(R u37 Z1990 37),Z5529,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2762,Z6164,Z2762,Z2762⟩⟩,⟨⟨(R Z351 u67 67),Z4012,(R Z7121 u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),Z5024,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,Z5669,Z2164,Z2164⟩,⟨(R Z2942 u89 89),Z6428,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z564 u67 67),Z4616,Z7360,(R Z564 u67 67)⟩,⟨(R u96 Z1601 96),Z5211,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),Z5801,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3099,Z6674,Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4843,(R (R Z7482 u13 13) u77 77),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1824,Z5342,Z1824,Z1824⟩,⟨(R u112 Z2436 112),Z5980,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3255,(R Z6833 u89 89),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3708,Z7004,(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),Z4966,Z7758,(R u96 Z1247 96)⟩,⟨Z2028,Z5555,Z2028,Z2028⟩,⟨Z2797,Z6288,Z2797,Z2797⟩⟩,⟨⟨Z385,Z4088,Z7141,Z385⟩,⟨Z1466,Z5044,Z1466,Z1466⟩,⟨Z2191,Z5715,Z2191,Z2191⟩,⟨Z2984,(R Z6517 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z697 u10 10),Z4734,(R (R (R Z7412 u13 13) u77 77) u89 89),(R Z697 u10 10)⟩,⟨(R u32 Z1637 32),Z5238,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2327,Z5832,Z2327,Z2327⟩,⟨Z3143,(R Z6720 u89 89),Z3143,Z3143⟩⟩,⟨⟨(R u82 Z1027 82),Z4879,Z7588,(R u82 Z1027 82)⟩,⟨Z1851,Z5375,Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z6020,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3330,Z6852,Z3330,Z3330⟩⟩⟩,⟨⟨⟨Z283,Z3763,(R (R Z7053 u13 13) u77 77),Z283⟩,⟨(R u74 Z1352 74),Z4983,Z7787,(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),Z5586,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2835 u115 115),(R (R Z6321 u13 13) u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u74 Z495 74),Z4232,(R (R (R Z7296 u13 13) u77 77) u89 89),(R u74 Z495 74)⟩,⟨(R u32 Z1522 32),Z5064,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2219,Z5745,Z2219,Z2219⟩,⟨(R (R Z3022 u57 57) u187 187),Z6548,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z770,Z4760,(R (R (R Z7441 u13 13) u77 77) u89 89),Z770⟩,⟨(R u96 Z1656 96),Z5271,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z5857,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3181,Z6742,Z3181,Z3181⟩⟩,⟨⟨(R u82 Z1134 82),Z4904,Z7616,(R u82 Z1134 82)⟩,⟨(R u37 Z1873 37),Z5413,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2628,Z6076,Z2628,Z2628⟩,⟨Z3434,Z6881,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z3875,(R (R Z7077 u13 13) u77 77),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1385,Z5004,Z1385,Z1385⟩,⟨Z2121,Z5631,Z2121,Z2121⟩,⟨Z2865,(R (R Z6340 u13 13) u77 77),Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4508,Z7329,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1560 96),Z5139,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2238,Z5773,Z2238,Z2238⟩,⟨(R Z3051 u115 115),Z6600,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4780,(R (R Z7459 u13 13) u77 77),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5304,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2404 48),(R (R Z5895 u13 13) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3225,(R (R Z6786 u13 13) u77 77),Z3225,Z3225⟩⟩,⟨⟨Z1173,Z4924,(R Z7700 u89 89),Z1173⟩,⟨Z1963,Z5477,Z1963,Z1963⟩,⟨(R (R Z2678 u114 114) u115 115),Z6129,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3514,Z6930,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3533,(R (R Z6939 u13 13) u77 77),(R u65 Z32 65)⟩,⟨Z1192,Z4929,(R Z7712 u89 89),Z1192⟩,⟨Z1970,Z5487,Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z6136,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z330,Z3880,(R Z7096 u89 89),Z330⟩,⟨Z1405,Z5011,Z1405,Z1405⟩,⟨Z2134,Z5646,Z2134,Z2134⟩,⟨Z2879,(R (R Z6346 u13 13) u77 77),Z2879,Z2879⟩⟩,⟨⟨Z542,Z4556,(R Z7347 u89 89),Z542⟩,⟨(R u32 Z1574 32),Z5172,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2243 48),Z5784,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3060,Z6639,Z3060,Z3060⟩⟩,⟨⟨Z936,Z4787,(R (R Z7471 u13 13) u77 77),Z936⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5309,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2409 48),Z5942,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3233,(R (R Z6791 u13 13) u77 77),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z161,Z3654,(R Z6988 u89 89),Z161⟩,⟨(R u32 Z1219 32),Z4945,Z7738,(R u32 Z1219 32)⟩,⟨Z2002,Z5540,Z2002,Z2002⟩,⟨Z2775,Z6244,Z2775,Z2775⟩⟩,⟨⟨Z359,Z4044,Z7128,Z359⟩,⟨(R u32 Z1432 32),Z5030,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z5692,Z2170,Z2170⟩,⟨Z2965,Z6436,Z2965,Z2965⟩⟩,⟨⟨(R Z591 u10 10),Z4648,Z7368,(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z5221,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z5810,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z6689,Z3105,Z3105⟩⟩,⟨⟨(R Z1010 u18 18),Z4854,(R (R Z7487 u13 13) u77 77),(R Z1010 u18 18)⟩,⟨Z1834,Z5356,Z1834,Z1834⟩,⟨(R u48 Z2461 48),Z5994,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3261,Z6839,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z262,Z3721,Z7018,Z262⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z4971,Z7764,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2039 48),Z5563,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z6300 u13 13) u77 77),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z403,Z4140,Z7153,Z403⟩,⟨(R u21 Z1484 21),Z5051,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2202,Z5724,Z2202,Z2202⟩,⟨(R Z2994 u114 114),(R Z6528 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z721 u77 77),Z4740,(R (R Z7418 u13 13) u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z5257,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5838,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3155,Z6727,Z3155,Z3155⟩⟩,⟨⟨Z1040,Z4887,Z7595,Z1040⟩,⟨Z1857,Z5381,Z1857,Z1857⟩,⟨(R u112 Z2480 112),Z6037,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3337,Z6864,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3829,Z7061,(R Z294 u66 66)⟩,⟨Z1364,Z4991,Z7792,Z1364⟩,⟨(R u112 Z2076 112),Z5610,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2841,(R (R Z6326 u13 13) u77 77),Z2841,Z2841⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4384,(R (R Z7302 u13 13) u77 77),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1533 32),Z5069,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,Z5751,Z2227,Z2227⟩,⟨Z3031,Z6565,Z3031,Z3031⟩⟩,⟨⟨Z775,Z4766,(R (R Z7447 u13 13) u77 77),Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5282,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),Z5862,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3191,Z6747,Z3191,Z3191⟩⟩,⟨⟨Z1148,Z4909,Z7629,Z1148⟩,⟨Z1924,Z5423,Z1924,Z1924⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6092,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3452,Z6892,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3566,(R (R Z6943 u13 13) u77 77),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1196 u85 85),Z4933,(R Z7716 u89 89),(R Z1196 u85 85)⟩,⟨Z1976,Z5503,Z1976,Z1976⟩,⟨Z2749,Z6149,Z2749,Z2749⟩⟩,⟨⟨Z340,Z3884,Z7101,Z340⟩,⟨(R Z1409 u89 89),Z5015,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2139,Z5653,Z2139,Z2139⟩,⟨Z2892,Z6409,Z2892,Z2892⟩⟩,⟨⟨Z550,Z4576,(R Z7352 u89 89),Z550⟩,⟨(R u32 Z1578 32),Z5192,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z5788,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3068,Z6652,Z3068,Z3068⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4816,(R (R Z7475 u13 13) u77 77),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1813 u67 67),Z5327,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2429 112),Z5956,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3248,Z6814,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z186,Z3672,Z6994,Z186⟩,⟨(R u96 Z1235 96),Z4949,Z7749,(R u96 Z1235 96)⟩,⟨Z2021,Z5545,Z2021,Z2021⟩,⟨(R Z2782 u114 114),Z6256,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z374,Z4060,Z7133,Z374⟩,⟨(R u96 Z1446 96),Z5034,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2178 74),Z5702,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6448,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z606 74),Z4688,Z7382,(R u74 Z606 74)⟩,⟨(R u32 Z1627 32),Z5230,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3121,Z6704,Z3121,Z3121⟩⟩,⟨⟨(R u82 Z1017 82),Z4861,(R Z7581 u89 89),(R u82 Z1017 82)⟩,⟨Z1843,Z5363,Z1843,Z1843⟩,⟨(R u48 Z2465 48),Z6006,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6844,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3739,Z7025,Z267⟩,⟨(R (R Z1328 u10 10) u18 18),Z4975,Z7776,(R (R Z1328 u10 10) u18 18)⟩,⟨(R u48 Z2047 48),Z5579,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,(R (R Z6310 u13 13) u77 77),Z2822,Z2822⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4172,Z7159,(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5056,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2206,Z5731,Z2206,Z2206⟩,⟨Z2999,Z6535,Z2999,Z2999⟩⟩,⟨⟨Z743,Z4750,(R (R Z7422 u13 13) u77 77),Z743⟩,⟨(R u96 Z1649 96),Z5264,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),Z5845,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3163,Z6732,Z3163,Z3163⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4897,Z7600,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1863,Z5394,Z1863,Z1863⟩,⟨(R u112 Z2484 112),(R (R Z6043 u13 13) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3393,Z6868,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3859,Z7067,(R Z299 u66 66)⟩,⟨Z1373,Z4995,Z7819,Z1373⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5616,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2847,(R (R Z6332 u13 13) u77 77),Z2847,Z2847⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4404,(R (R Z7306 u13 13) u77 77),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1547 96),Z5074,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2231,Z5759,Z2231,Z2231⟩,⟨Z3038,Z6580,Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4771,(R (R Z7451 u13 13) u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u2 Z1727 2),Z5288,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2387 112),Z5866,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3206,Z6770,Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1159 21),Z4913,(R Z7692 u89 89),(R u21 Z1159 21)⟩,⟨(R u37 Z1930 37),Z5453,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2671,Z6108,Z2671,Z2671⟩,⟨Z3460,Z6899,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3614,Z6962,(R u2 Z153 2)⟩,⟨(R Z1200 u85 85),Z4937,(R Z7726 u89 89),(R Z1200 u85 85)⟩,⟨(R u37 Z1981 37),Z5508,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6154,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z347 u67 67),Z3980,Z7106,(R Z347 u67 67)⟩,⟨Z1413,Z5019,Z1413,Z1413⟩,⟨(R Z2158 u10 10),Z5662,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2930 113),Z6414,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4596,Z7357,(R Z560 u67 67)⟩,⟨(R u32 Z1582 32),Z5197,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2260 48),Z5796,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3078,Z6664,Z3078,Z3078⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4824,(R (R Z7479 u13 13) u77 77),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z5337,Z1818,Z1818⟩,⟨(R u112 Z2433 112),(R (R Z5969 u13 13) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3252,(R Z6829 u89 89),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3683,Z6999,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z4956,Z7753,(R u96 Z1242 96)⟩,⟨(R Z2025 u101 101),Z5550,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2787,Z6280,Z2787,Z2787⟩⟩,⟨⟨Z380,Z4076,Z7138,Z380⟩,⟨(R u96 Z1456 96),Z5040,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2182 74),Z5707,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2978,(R Z6508 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4728,Z7392,(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1632 32),Z5234,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u37 Z2309 37),Z5827,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3132,Z6715,Z3132,Z3132⟩⟩,⟨⟨Z1022,Z4874,(R Z7585 u89 89),Z1022⟩,⟨Z1847,Z5372,Z1847,Z1847⟩,⟨(R u112 Z2472 112),Z6013,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6849,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z277,Z3760,Z7034,Z277⟩,⟨(R u82 Z1348 82),Z4979,Z7780,(R u82 Z1348 82)⟩,⟨(R u112 Z2061 112),Z5583,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2829,(R (R Z6314 u13 13) u77 77),Z2829,Z2829⟩⟩,⟨⟨(R u74 Z489 74),Z4212,Z7170,(R u74 Z489 74)⟩,⟨Z1519,Z5060,Z1519,Z1519⟩,⟨Z2212,Z5742,Z2212,Z2212⟩,⟨Z3018,Z6543,Z3018,Z3018⟩⟩,⟨⟨Z749,Z4757,(R (R (R Z7438 u13 13) u77 77) u89 89),Z749⟩,⟨(R u96 Z1653 96),Z5268,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z5852,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3168,Z6738,Z3168,Z3168⟩⟩,⟨⟨(R u21 Z1105 21),Z4901,Z7612,(R u21 Z1105 21)⟩,⟨Z1868,Z5405,Z1868,Z1868⟩,⟨(R u113 Z2516 113),Z6062,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3399,Z6876,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z310,Z3863,(R (R Z7073 u13 13) u77 77),Z310⟩,⟨Z1378,Z5000,Z7846,Z1378⟩,⟨Z2112,Z5623,Z2112,Z2112⟩,⟨Z2861,(R (R Z6336 u13 13) u77 77),Z2861,Z2861⟩⟩,⟨⟨Z522,Z4480,Z7326,Z522⟩,⟨(R u96 Z1557 96),Z5101,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2235,Z5767,Z2235,Z2235⟩,⟨(R Z3047 u115 115),Z6588,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4776,(R (R Z7456 u13 13) u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u114 114),Z5297,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2401,Z5870,Z2401,Z2401⟩,⟨Z3211,(R (R (R Z6782 u13 13) u77 77) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u21 Z1163 21),Z4921,(R Z7696 u89 89),(R u21 Z1163 21)⟩,⟨Z1943,Z5472,Z1943,Z1943⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6112 u13 13) u77 77),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3508,(R Z6921 u89 89),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z157 2),Z3618,(R Z6982 u89 89),(R u2 Z157 2)⟩,⟨(R u32 Z1212 32),Z4941,(R Z7732 u89 89),(R u32 Z1212 32)⟩,⟨(R u37 Z1991 37),Z5531,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2763,Z6168,Z2763,Z2763⟩⟩,⟨⟨(R Z352 u67 67),Z4016,(R Z7122 u89 89),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z5026,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2166 74),Z5671,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2946,Z6429,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4620,Z7363,Z565⟩,⟨(R u96 Z1602 96),Z5212,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2274 112),Z5804,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3100,Z6676,Z3100,Z3100⟩⟩,⟨⟨Z989,Z4848,(R (R Z7483 u13 13) u77 77),Z989⟩,⟨Z1826,Z5344,Z1826,Z1826⟩,⟨(R u112 Z2437 112),(R Z5986 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3256,(R Z6834 u89 89),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3710,Z7005,(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1255,Z4967,Z7760,Z1255⟩,⟨(R Z2029 u101 101),Z5557,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2807,Z6292,Z2807,Z2807⟩⟩,⟨⟨Z386,Z4092,Z7142,Z386⟩,⟨(R u21 Z1471 21),Z5045,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2192,Z5716,Z2192,Z2192⟩,⟨Z2985,(R Z6518 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z714 74),Z4735,(R (R Z7413 u13 13) u77 77),(R u74 Z714 74)⟩,⟨(R u32 Z1639 32),Z5240,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2333,Z5833,Z2333,Z2333⟩,⟨Z3145,Z6721,Z3145,Z3145⟩⟩,⟨⟨(R u82 Z1028 82),Z4880,Z7590,(R u82 Z1028 82)⟩,⟨Z1852,Z5376,Z1852,Z1852⟩,⟨(R u112 Z2476 112),Z6024,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3331,Z6853,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z287,Z3764,Z7055,Z287⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4985,Z7788,(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u112 Z2070 112),Z5588,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2836 u115 115),(R (R Z6322 u13 13) u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u74 Z497 74),Z4236,(R (R Z7297 u13 13) u77 77),(R u74 Z497 74)⟩,⟨(R u32 Z1523 32),Z5065,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,Z5746,Z2223,Z2223⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6552,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z771 u77 77),Z4761,(R (R (R Z7442 u13 13) u77 77) u89 89),(R Z771 u77 77)⟩,⟨(R u96 Z1657 96),Z5274,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),Z5858,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3182,Z6743,Z3182,Z3182⟩⟩,⟨⟨(R u82 Z1138 82),Z4905,Z7619,(R u82 Z1138 82)⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z5414,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨Z2645,Z6080,Z2645,Z2645⟩,⟨Z3436,Z6883,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z3876,(R (R Z7078 u13 13) u77 77),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1394,Z5006,Z1394,Z1394⟩,⟨Z2122,Z5637,Z2122,Z2122⟩,⟨Z2866,(R (R Z6341 u13 13) u77 77),Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4512,Z7330,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1561 96),Z5143,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2239,Z5774,Z2239,Z2239⟩,⟨Z3052,Z6632,Z3052,Z3052⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4781,(R (R Z7460 u13 13) u77 77),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨(R u48 Z2405 48),Z5914,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3226,(R (R Z6787 u13 13) u77 77),Z3226,Z3226⟩⟩,⟨⟨Z1180,Z4925,(R Z7701 u89 89),Z1180⟩,⟨Z1966,Z5478,Z1966,Z1966⟩,⟨(R Z2679 u115 115),Z6130,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3515,(R (R Z6933 u13 13) u77 77),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3536,(R (R Z6940 u13 13) u77 77),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1193,Z4930,(R Z7713 u89 89),Z1193⟩,⟨(R Z1971 u101 101),Z5493,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2731 u85 85) u101 101),Z6145,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩⟩,⟨⟨Z334,Z3881,Z7097,Z334⟩,⟨Z1406,Z5012,Z1406,Z1406⟩,⟨Z2135,Z5649,Z2135,Z2135⟩,⟨Z2887,(R (R Z6347 u13 13) u77 77),Z2887,Z2887⟩⟩,⟨⟨Z544,Z4560,(R Z7348 u89 89),Z544⟩,⟨(R u32 Z1575 32),Z5177,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2247 48),Z5785,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3061,Z6640,Z3061,Z3061⟩⟩,⟨⟨Z941,Z4804,(R (R Z7472 u13 13) u77 77),Z941⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5310,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2410 48),Z5946,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3234,(R (R Z6792 u13 13) u77 77),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u132 132),Z3656,(R Z6989 u89 89),(R (R Z166 u3 3) u132 132)⟩,⟨(R u32 Z1221 32),Z4946,Z7739,(R u32 Z1221 32)⟩,⟨Z2009,Z5541,Z2009,Z2009⟩,⟨Z2776,(R Z6250 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z360,Z4048,Z7130,Z360⟩,⟨(R u96 Z1440 96),Z5031,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2171 74),Z5695,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6437,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z593 74),Z4652,Z7378,(R u74 Z593 74)⟩,⟨(R u96 Z1607 96),Z5224,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),Z5811,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,Z6692,Z3108,Z3108⟩⟩,⟨⟨Z1014,Z4857,(R (R Z7488 u13 13) u77 77),Z1014⟩,⟨Z1837,Z5358,Z1837,Z1837⟩,⟨(R u48 Z2462 48),Z5995,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3262,Z6841,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z263,Z3733,Z7019,Z263⟩,⟨Z1307,Z4972,Z7765,Z1307⟩,⟨(R u48 Z2041 48),Z5564,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2815,(R (R (R Z6306 u13 13) u77 77) u89 89),Z2815,Z2815⟩⟩,⟨⟨Z404,Z4148,Z7154,Z404⟩,⟨(R Z1489 u13 13),Z5053,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2203,Z5727,Z2203,Z2203⟩,⟨(R Z2996 u114 114),(R Z6532 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z724,Z4742,(R (R Z7419 u13 13) u77 77),Z724⟩,⟨(R u96 Z1646 96),Z5259,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5840,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3156,Z6728,Z3156,Z3156⟩⟩,⟨⟨(R u21 Z1044 21),Z4888,Z7596,(R u21 Z1044 21)⟩,⟨Z1858,Z5387,Z1858,Z1858⟩,⟨(R u112 Z2481 112),Z6040,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3339,Z6865,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3830,Z7062,(R Z295 u66 66)⟩,⟨Z1369,Z4992,Z7793,Z1369⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨Z2843,(R (R Z6327 u13 13) u77 77),Z2843,Z2843⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4388,(R (R Z7303 u13 13) u77 77),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1534 32),Z5070,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2228,Z5752,Z2228,Z2228⟩,⟨Z3032,Z6567,Z3032,Z3032⟩⟩,⟨⟨Z777,Z4767,(R (R Z7448 u13 13) u77 77),Z777⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R u112 Z2378 112),Z5863,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3192,(R (R Z6764 u13 13) u77 77),Z3192,Z3192⟩⟩,⟨⟨(R u21 Z1149 21),Z4910,(R Z7688 u89 89),(R u21 Z1149 21)⟩,⟨(R u37 Z1925 37),Z5427,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6100,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3454,Z6894,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u2 Z61 2) u10 10) u18 18),Z3572,(R (R Z6944 u13 13) u77 77),(R (R (R u2 Z61 2) u10 10) u18 18)⟩,⟨(R Z1197 u85 85),Z4934,(R Z7721 u89 89),(R Z1197 u85 85)⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨Z2750,Z6150,Z2750,Z2750⟩⟩,⟨⟨Z341,Z3885,Z7103,Z341⟩,⟨(R Z1410 u89 89),Z5016,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2141,Z5658,Z2141,Z2141⟩,⟨(R u113 Z2921 113),Z6411,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4580,Z7353,Z554⟩,⟨(R u32 Z1579 32),Z5194,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),Z5792,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3074,Z6656,Z3074,Z3074⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4818,(R (R Z7476 u13 13) u77 77),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5330,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),Z5958,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3249,Z6815,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z187,Z3675,Z6995,Z187⟩,⟨(R u96 Z1236 96),Z4950,Z7750,(R u96 Z1236 96)⟩,⟨Z2022,Z5546,Z2022,Z2022⟩,⟨(R Z2783 u114 114),Z6265,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z377,Z4064,Z7134,Z377⟩,⟨(R u96 Z1450 96),Z5035,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z5704,Z2179,Z2179⟩,⟨Z2973,(R Z6496 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z616,Z4692,Z7388,Z616⟩,⟨(R u32 Z1628 32),Z5231,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u37 Z2300 37),Z5815,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z6708,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 Z1018 82),Z4867,(R Z7582 u89 89),(R u82 Z1018 82)⟩,⟨Z1844,Z5365,Z1844,Z1844⟩,⟨(R u48 Z2467 48),Z6008,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6845,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u134 134),Z3741,Z7029,(R (R Z271 u5 5) u134 134)⟩,⟨(R Z1330 u10 10),Z4976,Z7777,(R Z1330 u10 10)⟩,⟨(R u48 Z2048 48),Z5580,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2823,(R (R Z6311 u13 13) u77 77),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z447 65),Z4184,Z7161,(R u65 Z447 65)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5057,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2208,Z5732,Z2208,Z2208⟩,⟨Z3005,Z6536,Z3005,Z3005⟩⟩,⟨⟨Z744,Z4751,(R (R (R Z7434 u13 13) u77 77) u89 89),Z744⟩,⟨(R u96 Z1650 96),Z5265,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),Z5846,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3164,(R (R Z6733 u13 13) u77 77),Z3164,Z3164⟩⟩,⟨⟨Z1095,Z4898,Z7601,Z1095⟩,⟨Z1865,Z5396,Z1865,Z1865⟩,⟨(R u112 Z2485 112),(R (R Z6044 u13 13) u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3394,Z6871,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z300,Z3860,(R (R Z7069 u13 13) u77 77),Z300⟩,⟨Z1374,Z4996,Z7823,Z1374⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5618,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2852,(R (R Z6333 u13 13) u77 77),Z2852,Z2852⟩⟩,⟨⟨Z512,Z4436,(R Z7321 u89 89),Z512⟩,⟨(R u96 Z1548 96),Z5078,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2232,Z5760,Z2232,Z2232⟩,⟨Z3041,Z6582,Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4773,(R (R Z7452 u13 13) u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u2 Z1730 2),Z5289,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2388 112),Z5867,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3207,Z6773,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1160 21),Z4915,(R Z7693 u89 89),(R u21 Z1160 21)⟩,⟨(R u37 Z1931 37),Z5455,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2672,(R (R Z6109 u13 13) u77 77),Z2672,Z2672⟩,⟨Z3462,Z6900,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3615,Z6964,(R u2 Z154 2)⟩,⟨(R u32 Z1203 32),Z4938,(R Z7727 u89 89),(R u32 Z1203 32)⟩,⟨(R u37 Z1988 37),Z5524,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6156,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z348 u67 67),Z3984,(R Z7118 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1414 32),Z5020,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2159 u10 10),Z5665,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2933 113),Z6416,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u67 67),Z4600,Z7358,(R Z562 u67 67)⟩,⟨(R u96 Z1599 96),Z5198,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2261 48),Z5797,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3080,Z6668,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4837,(R (R Z7480 u13 13) u77 77),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1821,Z5339,Z1821,Z1821⟩,⟨(R u112 Z2434 112),(R (R Z5970 u13 13) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3253,(R Z6830 u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3684,Z7000,(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z4958,Z7754,(R u96 Z1244 96)⟩,⟨(R Z2026 u101 101),Z5551,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2795,Z6284,Z2795,Z2795⟩⟩,⟨⟨Z382,Z4080,Z7139,Z382⟩,⟨(R u96 Z1457 96),Z5041,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,Z5711,Z2183,Z2183⟩,⟨Z2979,(R Z6512 u89 89),Z2979,Z2979⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4732,Z7393,(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1634 32),Z5236,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u37 Z2312 37),Z5830,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3133,(R (R Z6716 u13 13) u77 77),Z3133,Z3133⟩⟩,⟨⟨Z1023,Z4875,(R Z7586 u89 89),Z1023⟩,⟨Z1848,Z5373,Z1848,Z1848⟩,⟨(R u112 Z2473 112),Z6014,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6850,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z281,Z3761,Z7035,Z281⟩,⟨(R u82 (R u74 Z1350 74) 82),Z4981,Z7781,(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u112 Z2064 112),Z5584,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,(R (R Z6315 u13 13) u77 77),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z491 74),Z4220,Z7172,(R u74 Z491 74)⟩,⟨(R u32 Z1520 32),Z5062,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2214,Z5743,Z2214,Z2214⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6544,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z767,Z4758,(R (R (R Z7439 u13 13) u77 77) u89 89),Z767⟩,⟨(R u96 Z1654 96),Z5269,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z5855,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3175,Z6739,Z3175,Z3175⟩⟩,⟨⟨(R Z1121 u18 18),Z4902,Z7614,(R Z1121 u18 18)⟩,⟨Z1869,Z5410,Z1869,Z1869⟩,⟨(R u113 Z2518 113),Z6064,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,Z6878,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z320,Z3873,(R (R Z7075 u13 13) u77 77),Z320⟩,⟨Z1379,Z5001,Z7851,Z1379⟩,⟨Z2113,Z5624,Z2113,Z2113⟩,⟨Z2862,(R (R Z6337 u13 13) u77 77),Z2862,Z2862⟩⟩,⟨⟨Z531,Z4484,Z7327,Z531⟩,⟨(R u96 Z1558 96),Z5107,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2236,Z5771,Z2236,Z2236⟩,⟨(R Z3049 u115 115),Z6592,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4777,(R (R Z7457 u13 13) u77 77),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5300,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2402 48),Z5871,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3222,(R (R Z6783 u13 13) u77 77),Z3222,Z3222⟩⟩,⟨⟨(R u21 Z1164 21),Z4922,(R Z7698 u89 89),(R u21 Z1164 21)⟩,⟨Z1950,Z5473,Z1950,Z1950⟩,⟨(R (R Z2676 u114 114) u115 115),Z6118,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3510,Z6922,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3619,(R Z6983 u89 89),Z158⟩,⟨(R u32 Z1215 32),Z4942,Z7734,(R u32 Z1215 32)⟩,⟨(R u37 Z1992 37),Z5534,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2764,(R (R Z6234 u13 13) u77 77),Z2764,Z2764⟩⟩,⟨⟨Z353,Z4020,(R Z7124 u89 89),Z353⟩,⟨(R u32 Z1426 32),Z5027,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2167,Z5678,Z2167,Z2167⟩,⟨Z2958,Z6432,Z2958,Z2958⟩⟩,⟨⟨Z574,Z4628,Z7364,Z574⟩,⟨(R u96 Z1603 96),Z5213,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),Z5805,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z6680,Z3101,Z3101⟩⟩,⟨⟨Z996,Z4850,(R (R Z7484 u13 13) u77 77),Z996⟩,⟨Z1828,Z5346,Z1828,Z1828⟩,⟨(R u48 Z2457 48),Z5990,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3257,(R Z6835 u89 89),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z247,Z3716,Z7007,Z247⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z4968,Z7761,(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2032 48),Z5558,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z6297 u13 13) u77 77),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z391,Z4100,Z7143,Z391⟩,⟨(R u21 Z1475 21),Z5046,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2193,Z5720,Z2193,Z2193⟩,⟨Z2988,(R Z6520 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z715 74),Z4736,(R (R Z7414 u13 13) u77 77),(R u74 Z715 74)⟩,⟨(R u32 Z1642 32),Z5246,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2342 u101 101),Z5834,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3152,Z6722,Z3152,Z3152⟩⟩,⟨⟨(R u82 Z1029 82),Z4881,Z7591,(R u82 Z1029 82)⟩,⟨Z1853,Z5377,Z1853,Z1853⟩,⟨(R u112 Z2477 112),Z6028,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3333,Z6854,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z288,Z3826,(R Z7057 u89 89),Z288⟩,⟨Z1360,Z4986,Z7789,Z1360⟩,⟨(R u112 Z2071 112),Z5589,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2838 u115 115),(R (R Z6323 u13 13) u77 77),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u74 Z498 74),Z4240,(R (R Z7298 u13 13) u77 77),(R u74 Z498 74)⟩,⟨(R u32 Z1530 32),Z5066,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6556,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z772 u77 77),Z4762,(R (R (R Z7443 u13 13) u77 77) u89 89),(R Z772 u77 77)⟩,⟨(R u96 Z1658 96),Z5275,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),Z5859,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3184,Z6744,Z3184,Z3184⟩⟩,⟨⟨(R u82 Z1139 82),Z4906,Z7620,(R u82 Z1139 82)⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z5415,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2646,Z6084,Z2646,Z2646⟩,⟨Z3437,Z6885,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z3877,(R (R Z7079 u13 13) u77 77),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1395,Z5007,Z1395,Z1395⟩,⟨Z2130,Z5638,Z2130,Z2130⟩,⟨Z2867,(R (R Z6342 u13 13) u77 77),Z2867,Z2867⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z4520,Z7331,(R (R Z537 u3 3) u139 139)⟩,⟨Z1570,Z5146,Z1570,Z1570⟩,⟨Z2240,Z5776,Z2240,Z2240⟩,⟨Z3054,Z6636,Z3054,Z3054⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4782,(R (R Z7468 u13 13) u77 77),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1770,Z5306,Z1770,Z1770⟩,⟨(R u48 Z2406 48),Z5930,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3228,(R (R Z6788 u13 13) u77 77),Z3228,Z3228⟩⟩,⟨⟨Z1181,Z4926,(R Z7702 u89 89),Z1181⟩,⟨Z1967,Z5479,Z1967,Z1967⟩,⟨(R Z2680 u114 114),Z6132,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3528,(R (R (R Z6935 u13 13) u77 77) u89 89),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40769 ok40769)
