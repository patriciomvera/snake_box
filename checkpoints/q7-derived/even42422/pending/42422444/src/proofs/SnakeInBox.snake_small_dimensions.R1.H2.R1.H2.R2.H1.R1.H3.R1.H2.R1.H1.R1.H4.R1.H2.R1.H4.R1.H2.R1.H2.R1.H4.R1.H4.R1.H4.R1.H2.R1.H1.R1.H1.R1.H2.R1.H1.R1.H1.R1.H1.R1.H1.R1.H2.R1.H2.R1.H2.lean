import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34783 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8781713118765142343716) (lf 90117)) (node (lf 12416524425) (lf 6641539518842936737816) (lf 12416524425) (lf 12416524425)) (node (lf 1062970472298815628) (lf 7896134299634698403884) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127393965) (lf 10066599958) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401546) (lf 3244399) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11363716799950966136868) (lf 7822131141761518780444) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443482325) (lf 918833288486420532) (lf 16443482325) (lf 16443482325)) (node (lf 139104664330421) (lf 1062958374515998790) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033067543) (lf 900827138327379996) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107765) (lf 7379481342685233922078) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 954865384040333370) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 8707502790911056789516) (lf 2072701) (lf 2072701))) (node (node (lf 14832345229) (lf 112158642372643) (lf 14832345229) (lf 14832345229)) (node (lf 178125984563204) (lf 9150422822457658785832) (lf 178125984563204) (lf 178125984563204)) (node (lf 1810593) (lf 9298140915524447191126) (lf 1810593) (lf 1810593)) (node (lf 3293453) (lf 90170020102166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 137452242026566) (lf 40134926016521)) (node (lf 130304812884109) (lf 6862999526919656341528) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978771065200838) (lf 1135001672554086444) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507192090831) (lf 1157562553523453978) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113811198713999) (lf 3309943) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292311) (lf 8043555121041219354652) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415303) (lf 1135006070600597556) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538359) (lf 1126030759531855982) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10330573028833030774792) (lf 900812289282998307) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341815) (lf 7527109338470707314718) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 918844283602698312) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527069) (lf 130851279847436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87421577519247) (lf 131949851967523) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 8043735271623384268840) (lf 5973286983) (lf 5973286983)) (node (lf 62129453998121) (lf 134151224172660) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375385) (lf 8781596017478249103382) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3227987) (lf 134156391448686) (lf 1138699)) (node (lf 16040452239) (lf 7822320290746845429784) (lf 16040452239) (lf 16040452239)) (node (lf 14027448525) (lf 8043735274921919152174) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107241) (lf 1318962) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398537) (lf 3416479) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 7822257242551085383708) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 7896134305132256542774) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554745) (lf 8781289765007005958152) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 50031738707979) (lf 954870335466537012) (lf 50031738707979) (lf 50031738707979)) (node (lf 516153) (lf 8855364983772758523934) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 9298086866831360507980) (lf 8523604059) (lf 8523604059)) (node (lf 1056895) (lf 8781325797102559870990) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 7379409277394614468624) (lf 1319065) (lf 1319065)) (node (lf 1044949476249747592) (lf 7600869300864496861228) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 1157552656710696968) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 135250265948186) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 8781695123058330501190) (lf 42334217805837)) (node (lf 11879686313) (lf 8043744270026546003992) (lf 11879686313) (lf 11879686313)) (node (lf 133605092925651) (lf 7379535397975390371892) (lf 133605092925651) (lf 133605092925651)) (node (lf 1126035163149394130) (lf 15972810785) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 14295474329) (lf 878304191582781456) (lf 14295474329) (lf 14295474329)) (node (lf 11584834534455804051482) (lf 8043735265026314502172) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368537) (lf 9150485882748046737466) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 129751499767816) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983952629915) (lf 918844288233209928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 7895981175048344272936) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 7896161339924160348238) (lf 761945) (lf 761945)) (node (lf 3318163) (lf 891790796242960398) (lf 3318163) (lf 3318163))) (node (node (lf 12282355881) (lf 8043681215233716191248) (lf 12282355881) (lf 12282355881)) (node (lf 1486246156383649802) (lf 7896044227642150830124) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 68727060930605) (lf 1157559254048997388) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195187) (lf 134151425392676) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 15570108466) (lf 1597579)) (node (lf 128104447385737) (lf 8043492068447412797464) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 7896161321232462676012) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930401964) (lf 1157552657650221078) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 25840603766799) (lf 3441009) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058213) (lf 9150296715071022415900) (lf 12685058213) (lf 12685058213)) (node (lf 65427317907539) (lf 927840487741177908) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135041812513849524) (lf 1157554860700041298) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782161559) (lf 963877533110681628) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 9297942726354516951070) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051474) (lf 8855419042361449857082) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68727732019261) (lf 82472767504396) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1302559) (lf 981901280086278228) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 7822320299542938452008) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 9298239996915272777818) (lf 2105553) (lf 2105553)) (node (lf 3244303) (lf 10066739222) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083120300036) (lf 3424585) (lf 134154512400466) (lf 9740205152083120300036)) (node (lf 8707709976289488437388) (lf 7896017195049270280216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 9150395804158429397038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957436268750) (lf 90163309215777) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 783713206245908618) (lf 3449251) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287310998) (lf 6862972507520915324956) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211661586583) (lf 7896044233139708969014) (lf 118211661586583) (lf 118211661586583)) (node (lf 136356019716278) (lf 1126035157578367094) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 12416393353) (lf 963877533915988008) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 8043618172535514284062) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 7896161336625625464904) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 891789696731332620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218076303) (lf 138551552360572) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436416009) (lf 981877086199955496) (lf 5436416009) (lf 5436416009)) (node (lf 1621357445551554600) (lf 725157614459142152) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490073) (lf 9076870023447705403414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1812062219) (lf 3391829) (lf 137455329034356) (lf 1812062219)) (node (lf 3288719377) (lf 900803496814116888) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 9298122879135705120814) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856721) (lf 13288874054) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 3539325) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 9297996768450533867548) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 954863185017077814) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 84671522357256) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10404369013426501148682) (lf 107214464335924) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 499769) (lf 8043735266125826129950) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 9298113888429124780108) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 738668407570071566) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 6107553869) (lf 9297969755648862617644) (lf 6107553869) (lf 6107553869)) (node (lf 8255299691) (lf 1107974028146950152) (lf 8255299691) (lf 8255299691)) (node (lf 3326245) (lf 1107970178647736346) (lf 3326245) (lf 3326245)))) (node (node (node (lf 86321394720907) (lf 3228003) (lf 9076870056433054236754) (lf 86321394720907)) (node (lf 16174686377) (lf 981868290106933272) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113218) (lf 8043618184630142189620) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 17248977012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14228357272) (lf 963877532305375248) (lf 14228357272) (lf 14228357272)) (node (lf 104466222637210) (lf 9298140883638609985564) (lf 104466222637210) (lf 104466222637210)) (node (lf 9150562459341049888920) (lf 7896125300132025040954) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 13946306040904549089338) (lf 137448081276936) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 33537051025421) (lf 1080973869248479267) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 7379508369780556333096) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 981897976920883278) (lf 729121) (lf 729121)) (node (lf 3449251) (lf 9076689875064563744782) (lf 3449251) (lf 3449251))) (node (node (lf 1491118) (lf 8855364976076177129488) (lf 1491118) (lf 1491118)) (node (lf 663629) (lf 7822320301741961707564) (lf 663629) (lf 663629)) (node (lf 13429788193594314407980) (lf 10805690382) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326259) (lf 945846087204618276) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 73733) (lf 3178821) (lf 16509747250) (lf 73733)) (node (lf 11068532865974057410572) (lf 7895963151853741735960) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100949364644900102929432590) (lf 8043744281021662281772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929839) (lf 1125988427595989014) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9961593097067841052682) (lf 3539313) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1098981675520925860) (lf 6862945485923151052828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907479) (lf 954862085505450036) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511223) (lf 1126027460996972648) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117659959230615) (lf 1135014318951071772) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685058221) (lf 8043591150937750011934) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820241050) (lf 9298239979323086733370) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658419772) (lf 7748371178268217606156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636696870927) (lf 1135024766928781398) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167279687) (lf 7600977385056530694184) (lf 179226167279687) (lf 179226167279687)) (node (lf 23757406242) (lf 1135026961321525338) (lf 23757406242) (lf 23757406242)) (node (lf 3457297) (lf 129752439291926) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110511187435657) (lf 3195211) (lf 130857453863016) (lf 110511187435657)) (node (lf 1360121175547961358) (lf 7896026202248525037592) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 7583965263) (lf 837765196658720814) (lf 7583965263) (lf 7583965263)) (node (lf 131407344681134) (lf 1157540563961659428) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 927837191354310794) (lf 3187075) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 7600869292068403839004) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 7822320307239519846454) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7305541231908302716936) (lf 2039929) (lf 2039929))) (node (node (lf 17044376608779) (lf 954870334929666092) (lf 17044376608779) (lf 17044376608779)) (node (lf 8523341855) (lf 837756400565698590) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 9150566955237920948296) (lf 14832804045) (lf 14832804045)) (node (lf 69827243663423) (lf 9002902897670079692812) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8191210140627843072142) (lf 7526956208386795044880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614601) (lf 7527055302971760164908) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 9127075848) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293467) (lf 9224110711864247484442) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10403029131) (lf 3424599) (lf 1071972167417741362) (lf 10403029131)) (node (lf 7583703085) (lf 7822347312344609701912) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 1135002772065714222) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 14093918290) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316510998665) (lf 3441023) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622825) (lf 7822338307344378200092) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 9298140897932261146678) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 7305649318299359805448) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102814874558603) (lf 100064014286883) (lf 102814874558603) (lf 102814874558603)) (node (lf 1056825) (lf 8855419026968287068190) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 9298140910026889052236) (lf 14967070927) (lf 14967070927)) (node (lf 3187075) (lf 108861181181966) (lf 3187075) (lf 3187075))) (node (node (lf 10773096719422698307588) (lf 8043591143241168617488) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107537419) (lf 7527091331768779194412) (lf 6107537419) (lf 6107537419)) (node (lf 16846266603) (lf 1157507577001721868) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 8781713113267584204826) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112710479093899) (lf 3178857) (lf 112710479093899) (lf 112710479093899)) (node (lf 1378133375302656034) (lf 6346391615862070296604) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 64327672045651) (lf 8043681235024925491252) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675407238955171892) (lf 16778215457) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1237015) (lf 107212048416784) (lf 1237015) (lf 1237015)) (node (lf 137451705688218) (lf 1134992876461064220) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087579) (lf 9298077849736501100602) (lf 6376087579) (lf 6376087579)) (node (lf 138005018534075) (lf 9002902895471056437256) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10478164998020239958028) (lf 1135017070347386952) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105505) (lf 7379517376979811090472) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 1135020364251758670) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 8781695092272004923406) (lf 3178761) (lf 3178761))) (node (node (lf 10920940896786848227336) (lf 1134986279391297552) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7315496973) (lf 900814491930394668) (lf 7315496973) (lf 7315496973)) (node (lf 132507057873101) (lf 891801246435426318) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359031) (lf 9224263839749136498724) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1122313) (lf 3293509) (lf 129755660517446) (lf 1122313)) (node (lf 130304007577741) (lf 9297933715856727310360) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491847) (lf 981879285223211052) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 1157540563290570778) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87420906365067) (lf 3162487) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512784544570728498) (lf 756690507761254428) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 103367511432038939215151126) (lf 9150566944242804670516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537923153974) (lf 1157560360003092588) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10330428900450345598984) (lf 900827138461597726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091053) (lf 8043600158137004769310) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 1135009369135480890) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 108861046964236) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52228882882575) (lf 119859854688346) (lf 52228882882575) (lf 52228882882575)) (node (lf 113263121064130) (lf 918826691416653864) (lf 113263121064130) (lf 113263121064130)) (node (lf 16242262210) (lf 88520082333708) (lf 16242262210) (lf 16242262210)) (node (lf 3211543) (lf 137449020801046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 109961364504713) (lf 3342667) (lf 130857722298476) (lf 109961364504713)) (node (lf 11879702671) (lf 7896044216647034552344) (lf 11879702671) (lf 11879702671)) (node (lf 5436448785) (lf 8855355985369596788782) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184944) (lf 1098968479837356068) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 44531361898509) (lf 3309947) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639541) (lf 819740902544556060) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 900819989488533558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445145505848) (lf 78074452492296) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738724379) (lf 1080959575597105187) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 8855355976573503766558) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9298276015816687157320) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 9003056020057410568204) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 6862891436130552741904) (lf 270361) (lf 270361)) (node (lf 128107132035209) (lf 783720901618548780) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033337000) (lf 88519813251080) (lf 131957033337000) (lf 131957033337000)) (node (lf 3473693) (lf 127553684439066) (lf 3473693) (lf 3473693)))) (node (node (node (lf 24740152582149) (lf 3408225) (lf 1126030756914511922) (lf 24740152582149)) (node (lf 11879702701) (lf 7896161310237346398232) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 7600878312461798129716) (lf 185823237144659) (lf 185823237144659)) (node (lf 16443662547) (lf 17248878696) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850316) (lf 107214597963811) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 918820094346887196) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885015) (lf 1135007170112225334) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 9127215112) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194820747) (lf 963877535123947578) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564849) (lf 1080950780444147742) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1080976069211586636) (lf 14966972575) (lf 14966972575)) (node (lf 3252619) (lf 130851414065166) (lf 3252619) (lf 3252619))) (node (node (lf 98967590600869) (lf 7600896307069098344464) (lf 98967590600869) (lf 98967590600869)) (node (lf 7181295627) (lf 7379535393577343860780) (lf 7181295627) (lf 7181295627)) (node (lf 68726792478797) (lf 9396297740) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359023) (lf 115459727441956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 6862900449926877265948) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 7822338320538517733428) (lf 134705007206611) (lf 134705007206611)) (node (lf 134706483601589) (lf 135247849472033) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 878297595318222876) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 7527046288075924013086) (lf 4094124061) (lf 4094124061)) (node (lf 8255135771) (lf 927843786276061242) (lf 8255135771) (lf 8255135771)) (node (lf 1135045111048782010) (lf 9224416946743304585224) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 103914386186381) (lf 981896882039767116) (lf 103914386186381) (lf 103914386186381)) (node (lf 5704884297) (lf 7527109343968265453608) (lf 5704884297) (lf 5704884297)) (node (lf 1826977) (lf 9298140914424935563348) (lf 1826977) (lf 1826977)) (node (lf 3326217) (lf 9076870019049658892302) (lf 3326217) (lf 3326217))) (node (node (lf 11342749833) (lf 8043483061248158040088) (lf 11342749833) (lf 11342749833)) (node (lf 120960239378572) (lf 8043699245025388494892) (lf 120960239378572) (lf 120960239378572)) (node (lf 130307900154029) (lf 1071945231530573838) (lf 130307900154029) (lf 130307900154029)) (node (lf 3522871) (lf 9076743930354720194596) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 9224443983734231646244) (lf 286725)) (node (lf 15637881001) (lf 6862900447727854010392) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 8043708252224643252268) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416012) (lf 10805755926) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 918828892453707914) (lf 3285391) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622757) (lf 7895918118056491204636) (lf 12416622757) (lf 12416622757)) (node (lf 1098999269854716114) (lf 7896134304032744914996) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863572) (lf 1157554859894734918) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047979033116695) (lf 918841536836894748) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 7600842271570151194654) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 8043744288718243676218) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084845) (lf 9002650696090946486284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832607389) (lf 112163273293900) (lf 14832607389) (lf 14832607389)) (node (lf 178126521434116) (lf 9297996775047603634216) (lf 178126521434116) (lf 178126521434116)) (node (lf 1777873) (lf 981902374967394390) (lf 1777873) (lf 1777873)) (node (lf 3326221) (lf 8560027923010472411158) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926082057) (lf 3260743) (lf 127557442535506) (lf 40134926082057)) (node (lf 846773498580074636) (lf 7379508360984463310872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378695822) (lf 7822230230848925761582) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507192090799) (lf 11006148641) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113810124955787) (lf 3342711) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454263) (lf 8855211860285916020764) (lf 16577454263) (lf 16577454263)) (node (lf 119311441649815) (lf 7379535399074901999670) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775308983) (lf 1108019656671526945) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10268893321) (lf 900827139132686376) (lf 10268893321) (lf 10268893321)) (node (lf 4228341807) (lf 7600896314765679738910) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 7822347338732888768584) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527037) (lf 134149814779916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014032031895) (lf 131954482593904) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047028807) (lf 954855488435683368) (lf 7047028807) (lf 7047028807)) (node (lf 66527500509225) (lf 137449759055994) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408153) (lf 8781695096670051434518) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006739467) (lf 3277139) (lf 135255903092846) (lf 1006739467)) (node (lf 1071961176731410574) (lf 7896107267041817853976) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 9150539919346505515054) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 1056818) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 8043618171436002656284) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 9298086854736732602422) (lf 5973401673) (lf 5973401673)) (node (lf 136905775456473) (lf 9076437670186895654920) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404224882845128286218) (lf 963877534721294388) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516145) (lf 9298086841542593069086) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 927853681880711244) (lf 6376087583) (lf 6376087583)) (node (lf 1056893) (lf 84671925010446) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 8043492064049366286352) (lf 1319057) (lf 1319057)) (node (lf 1044953874296258696) (lf 7822230229749414133804) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 1157554855733985288) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 137449289236506) (lf 3178789) (lf 3178789)))) (node (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 9224471024023693590598) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 9298122867041077215256) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739748034) (lf 7527109350565335220276) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2007157) (lf 15973228654) (lf 2007157) (lf 2007157))) (node (node (lf 14295670937) (lf 900799095143424016) (lf 14295670937) (lf 14295670937)) (node (lf 11585104751533025091610) (lf 9298122869240100470812) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885001) (lf 9298059835337991585850) (lf 16711885001) (lf 16711885001)) (node (lf 67627146502203) (lf 130851011411976) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 981886983818403978) (lf 927851479636181027) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548449) (lf 8043555127638289121320) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 954876379156611150) (lf 761937) (lf 761937)) (node (lf 3326211) (lf 1071934784022134798) (lf 3326211) (lf 3326211))) (node (node (lf 12215238824) (lf 8043699229632225706000) (lf 12215238824) (lf 12215238824)) (node (lf 1486246157188956170) (lf 8043618180232095678508) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 62129722466349) (lf 1157560353560641548) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227955) (lf 135250937036836) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1589386) (lf 3506497) (lf 15838576690) (lf 1589386)) (node (lf 8560118009301034107016) (lf 9150296712871999160344) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449731087) (lf 8043735273822407524396) (lf 7449731087) (lf 7449731087)) (node (lf 1135039063399170220) (lf 1157554856673509398) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43432789811215) (lf 3457393) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460773) (lf 9297870667660967264284) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 7896161325630509187124) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982617780) (lf 1126015366369067090) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782210711) (lf 981891931620196380) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 6715425577628246376478) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 9150566947541339553850) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 68727329366109) (lf 84671790792716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 17044242358287) (lf 1117009268907638868) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 7896107275837910876200) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 1080983765792981082) (lf 1712289) (lf 1712289)) (node (lf 3375377) (lf 108861718052886) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152083657170948) (lf 3457353) (lf 135254024044626) (lf 9740205152083657170948)) (node (lf 1433647) (lf 9297969744653746339864) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 819750798149206062) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 131957436268718) (lf 90168610930724) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 927828394321764490) (lf 3473785) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 8043564128240474112028) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 8043618185729653817398) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117028513516011702) (lf 5239505895649074839560) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14563877001) (lf 900814488306286627) (lf 14563877001) (lf 14563877001)) (node (lf 8523341879) (lf 8855274911780210950174) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 954873080621727816) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 1044912086343630860) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 5756068777307456864272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7047028745) (lf 1080956278002286632) (lf 7047028745) (lf 7047028745)) (node (lf 1621361843598065704) (lf 725162012505718792) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522841) (lf 9076897045045469675542) (lf 3522841) (lf 3522841)))) (node (node (node (lf 122891) (lf 3424597) (lf 137455463252086) (lf 122891)) (node (lf 7583703087) (lf 8043699234030272217112) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 9298140893534214635566) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 17248600134) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 837755301054070812) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 8043744286519220420662) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 9224065665972369047560) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421711769739) (lf 981891933365026870) (lf 87421711769739) (lf 87421711769739)) (node (lf 499761) (lf 954849990877544478) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 954875279644983372) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 7748371179367729233934) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 9297933711458680799248) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181295693) (lf 810742499382820908) (lf 7181295693) (lf 7181295693)) (node (lf 909419) (lf 1157560353292206088) (lf 909419) (lf 909419)) (node (lf 3424553) (lf 1125984577425653786) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95117487743115) (lf 3260771) (lf 9076897078030818508882) (lf 95117487743115)) (node (lf 16174686353) (lf 1080947481909264408) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 9297996781644673400884) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768852) (lf 16509747233) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 116560313417880) (lf 1080943082922598416) (lf 116560313417880) (lf 116560313417880)) (node (lf 137451705696443) (lf 981870489130188828) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 8043699252721969889338) (lf 1794139) (lf 1794139)) (node (lf 139105067229403) (lf 891787497708077064) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 51129237069837) (lf 1080973874818842696) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105529) (lf 7527082322370501181480) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 9150666037728258162766) (lf 1056849) (lf 1056849)) (node (lf 3482023) (lf 8560235084195285319694) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 7896161305839299887120) (lf 1384489) (lf 1384489)) (node (lf 893005) (lf 7896107278036934131756) (lf 893005) (lf 893005)) (node (lf 13429734148749316948012) (lf 9530515470) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391797) (lf 1071946878650040356) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 2483134469) (lf 3195205) (lf 16778215474) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 756688308737998872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967751) (lf 9298122878036193493036) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 10335035418) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593105863934074890) (lf 3178869) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1499191) (lf 7527028272577902870556) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 8043744285419708792884) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 1157562558757945448) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 107212853723164) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058205) (lf 6863008537417445982238) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331868826) (lf 1080966173606936634) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658288700) (lf 8707601870102859120652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915343) (lf 117660831432790) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167328839) (lf 7822338313941447966760) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990891) (lf 1117024657439916144) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 130851950936086) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 134155988795496) (lf 110512261177481)) (node (lf 1360147564766560303) (lf 8043600154838469885976) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 5436465169) (lf 7600959373956556062766) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 1157552658589745188) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 8043591149838238384156) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 7896107283534492270646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 8559919828922833928200) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673631771) (lf 963877534184423468) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 7600959365160463040542) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 9298140907827865796680) (lf 16980353237) (lf 16980353237)) (node (lf 69826975227999) (lf 9224263826554996965388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1318945) (lf 7895891089861657165840) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 7600842279266732589100) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 10805641224) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326235) (lf 10335174682) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10403045515) (lf 3391835) (lf 1108000964973576242) (lf 10403045515)) (node (lf 3288670225) (lf 7896134288639582126104) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 6863008549512073887796) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 17248698450) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114908697043081) (lf 3473791) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 981884782781349942) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 7748371176069194350600) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603019) (lf 107214598553654) (lf 120407060603019) (lf 120407060603019)) (node (lf 96718788214909369626001440) (lf 9150566932148176764958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 981896877409255500) (lf 14967070879) (lf 14967070879)) (node (lf 3195139) (lf 115458251046926) (lf 3195139) (lf 3195139))) (node (node (lf 10773132748219717271556) (lf 7896026197850478526480) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7181279243) (lf 7600878308063751618604) (lf 7181279243) (lf 7181279243)) (node (lf 16846282987) (lf 738678858970333196) (lf 16846282987) (lf 16846282987)) (node (lf 3391789) (lf 9003083049351756234778) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 1378133375436873762) (lf 6420178592157042720796) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7852433491) (lf 9298059832039456702516) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 17249026170) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 30238650343447) (lf 878288798956634136) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 6862945487022662680606) (lf 1548349) (lf 1548349)) (node (lf 8255135827) (lf 918836587021303866) (lf 8255135827) (lf 8255135827)) (node (lf 138004481663163) (lf 9224263824355973709832) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10537361549) (lf 109959619084323) (lf 10537361549) (lf 10537361549)) (node (lf 9445588753034933305504) (lf 7896026211044618059816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 8043744303011894837332) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 9076842997451894620174) (lf 3211529) (lf 3211529))) (node (node (lf 89464347826477860678565896) (lf 5829873772398985314328) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306155323533) (lf 7600977387255553949740) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 1044923633766301710) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408183) (lf 8560235096289913225252) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 13745036271621) (lf 3342661) (lf 130855172161606) (lf 13745036271621)) (node (lf 103915460010125) (lf 7895990173451506008088) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 9298239971626505338924) (lf 122609439662223) (lf 122609439662223)) (node (lf 13503584177088541573166) (lf 1157552657918656538) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 113809185431691) (lf 3211639) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544570728470) (lf 6641602571436743295004) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 103367511432038939215052822) (lf 9298140896832749518900) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684412239320891446) (lf 1126029660020228204) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330573015638421454856) (lf 927828389891694622) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16980091037) (lf 9297978755151535980574) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 8855355999663247949896) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 115458116829196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52231030431767) (lf 1117024657037197347) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661167575234) (lf 8043708250025619996712) (lf 117661167575234) (lf 117661167575234)) (node (lf 1908841) (lf 141302814277665) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 1107967979624480790) (lf 3227927) (lf 3227927)))) (node (node (node (lf 109962438246537) (lf 3359055) (lf 134156257230956) (lf 109962438246537)) (node (lf 16040468655) (lf 8043618169236979400728) (lf 16040468655) (lf 16040468655)) (node (lf 7583965257) (lf 918829989951537198) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991998988336) (lf 1107975676205760545) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175854089) (lf 3342715) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 7379535384781250838556) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 9298077847537477845046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955257345633878072) (lf 7305550239107557474312) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 32437673615371) (lf 1135014320159031342) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819292319) (lf 9298077834343338311710) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1117002667207360584) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186097745982) (lf 6051207674188580175886) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 8043483056850111528976) (lf 270353) (lf 270353)) (node (lf 128107668906121) (lf 6862999537914772619308) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355079848104) (lf 891801246032773128) (lf 136355079848104) (lf 136355079848104)) (node (lf 3490077) (lf 129752707727386) (lf 3490077) (lf 3490077)))) (node (node (node (lf 24740957921293) (lf 3440993) (lf 1108019656671526962) (lf 24740957921293)) (node (lf 11879702697) (lf 8043735262827291246616) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 7896026217641687826484) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846348531) (lf 15838576673) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850312) (lf 878287698908119056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638576115739) (lf 8043708243428550230044) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384921) (lf 7896107285733515526202) (lf 14564384921) (lf 14564384921)) (node (lf 68727732002907) (lf 108860778528776) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 120409073901723) (lf 981891933633462330) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564833) (lf 1134993975972691998) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 9298276018015710412876) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 134149948997646) (lf 3260675) (lf 3260675))) (node (node (lf 11544101029) (lf 8043618164838932889616) (lf 11544101029) (lf 11544101029)) (node (lf 7181393931) (lf 7527109346167288709164) (lf 7181393931) (lf 7181393931)) (node (lf 68726792478765) (lf 17248124940) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457327) (lf 127554355527716) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112711552966797) (lf 3178861) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325524299813) (lf 7379409283991684235292) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832804051) (lf 7896125296833490157620) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 135250735710258) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252030385236410391) (lf 878300893853155356) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107771) (lf 8043555122140730982430) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 7896161328929044070458) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135045110511911098) (lf 9076861008551869251592) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 121506572230797) (lf 1080976068271767587) (lf 121506572230797) (lf 121506572230797)) (node (lf 5167980549) (lf 7600896320263237877800) (lf 5167980549) (lf 5167980549)) (node (lf 1810649) (lf 981901275455766612) (lf 1810649) (lf 1810649)) (node (lf 3178765) (lf 9224443971639603740686) (lf 3178765) (lf 3178765))) (node (node (lf 15637749925) (lf 9150287705672744402968) (lf 15637749925) (lf 15637749925)) (node (lf 129756332400780) (lf 8855355984270085161004) (lf 129756332400780) (lf 129756332400780)) (node (lf 139104396091597) (lf 1157555955648282638) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359035) (lf 9224317882944665042980) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286731) (lf 3408193) (lf 13288128562) (lf 286731)) (node (lf 15637749897) (lf 7822131139562495524888) (lf 15637749897) (lf 15637749897)) (node (lf 7449731143) (lf 8855364991469339918380) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399415980) (lf 17248206870) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 918828892453732493) (lf 3375473) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 8043492070646436053020) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8043708256622689763380) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 1098987168514752545) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 100615985504407) (lf 927848736091652124) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 7822203200455068467230) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 9298122885732774887482) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732084829) (lf 9076437672385918910476) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730829) (lf 1080977167783411747) (lf 121508719730829) (lf 121508719730829)) (node (lf 178126521466884) (lf 837761898123837480) (lf 178126521466884) (lf 178126521466884)) (node (lf 2105561) (lf 1080981566769725526) (lf 2105561) (lf 2105561)) (node (lf 3162383) (lf 8781388851895389683734) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061028098951421956) (lf 3293511) (lf 129756465823826) (lf 9740061028098951421956)) (node (lf 1062952877965025444) (lf 7527082313574408159256) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1071971074416623758) (lf 7896017207143898185774) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507191861423) (lf 11007172644) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198697611) (lf 3408249) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802505322647) (lf 9297933718055750565916) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 7527109351664846848054) (lf 122609976631495) (lf 122609976631495)) (node (lf 135805995245751) (lf 1157560360539963508) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416393367) (lf 918841537642201128) (lf 12416393367) (lf 12416393367)) (node (lf 4228341791) (lf 7822257243650597011486) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 8855365006862502707272) (lf 6241755165) (lf 6241755165)) (node (lf 139104127525053) (lf 135249326424076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122606218076311) (lf 1135043453861691427) (lf 122606218076311) (lf 122606218076311)) (node (lf 4899528713) (lf 8043744278822639026216) (lf 4899528713) (lf 4899528713)) (node (lf 1621361844068098120) (lf 725156514947497992) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424537) (lf 8781713111068560949270) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1812045835) (lf 3293523) (lf 137454926381166) (lf 1812045835)) (node (lf 1450033) (lf 8043681219631762702360) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 9298113871936450363438) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107185) (lf 2105394) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 82209907429036952849072136) (lf 3473789) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 8855274910680699322396) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 927841587252805686) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238745) (lf 9224011622776840503304) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404368998033204142090) (lf 981891933230809140) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516129) (lf 927828393113272350) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 7896161338824648720460) (lf 6376054863) (lf 6376054863)) (node (lf 1056889) (lf 8707556835206096961550) (lf 1056889) (lf 1056889))) (node (node (lf 303139) (lf 8043537100045640073232) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 7896017206044386557996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255283307) (lf 1071945231127920648) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 1044919782925025306) (lf 3260709) (lf 3260709)))) (node (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 8781713144053909782610) (lf 81000834017446539126980612)) (node (lf 16174686381) (lf 963853891597418520) (lf 16174686381) (lf 16174686381)) (node (lf 1089988771796639938) (lf 7600896326860307644468) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 68727597867093) (lf 17248927854) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295670941) (lf 900827137522073616) (lf 14295670941) (lf 14295670941)) (node (lf 138001394393243) (lf 8855419025868775440412) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 900822188511789114) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445885018) (lf 134149546344456) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 981886983952621706) (lf 927851487487967304) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105533) (lf 7527055300772736909352) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 9298122896727891165262) (lf 729169) (lf 729169)) (node (lf 3350935) (lf 7748524301755060109326) (lf 3350935) (lf 3350935))) (node (node (lf 1425576) (lf 918813497277120528) (lf 1425576) (lf 1425576)) (node (lf 1486246157188972554) (lf 9297996777246626889772) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 68726792233005) (lf 1125988426924900364) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 137449960325156) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 872488965) (lf 3522881) (lf 15972810802) (lf 872488965)) (node (lf 1417261) (lf 9297870665461944008728) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 9298113870836938735660) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 1157559254720086038) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 3482023) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443220149) (lf 711654511487467548) (lf 16443220149) (lf 16443220149)) (node (lf 47834326425623) (lf 8043735278220454035508) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 1157554862176436328) (lf 2023543) (lf 2023543))) (node (node (lf 100066162573463) (lf 1080949679992365084) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107357) (lf 6862999530218191224862) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 9298140900131284402234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 9224065668171392303116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696870935) (lf 1135023667417153620) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762757857351) (lf 8043681228427855724584) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 9298276025712291807322) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408145) (lf 115458787917846) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760605869320014209028) (lf 3490121) (lf 137453047332946) (lf 79791760605869320014209028)) (node (lf 61026184060943) (lf 810731504266543128) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465229) (lf 8043618181331607306286) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913600174) (lf 141298250432548) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837190414786698) (lf 3506553) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 6862999529118679597084) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 9297996782744185028662) (lf 122609976533143) (lf 122609976533143)) (node (lf 136356019486902) (lf 6051162634893771505672) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7969822190145161576584) (lf 900827139401121836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 9150422816960100646942) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 9298122893429356281928) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 7748524300655548481548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104918) (lf 5829855753602429288464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 1134999473530830888) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 1157507576733286408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244315) (lf 90170288537626) (lf 3244315) (lf 3244315)))) (node (node (node (lf 221195) (lf 3539285) (lf 1044943972181000242) (lf 221195)) (node (lf 3288703017) (lf 9298077831044803428376) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 9298239972726016966702) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 14093533217) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 8043681221830785957916) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 9298122883533751631926) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 90169080578056) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 1080963973643681827) (lf 102815008792731) (lf 102815008792731)) (node (lf 499745) (lf 8043744273325080887326) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 9298122895628379537484) (lf 8523603999) (lf 8523603999)) (node (lf 2105585) (lf 8707601871202370748430) (lf 2105585) (lf 2105585))) (node (node (lf 88253503491431971867082756) (lf 774698309201002512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231051) (lf 6863008545114027376684) (lf 5302231051) (lf 5302231051)) (node (lf 1007723) (lf 1125988426656464904) (lf 1007723) (lf 1007723)) (node (lf 3457321) (lf 7748524308352129875994) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112709673787531) (lf 3309923) (lf 9076897092324469669996) (lf 112709673787531)) (node (lf 32439284441139) (lf 1134990677437808664) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385299) (lf 7527172400960118521908) (lf 5973385299) (lf 5973385299)) (node (lf 1675407239156768820) (lf 16510099574) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14228553880) (lf 1134986279256350736) (lf 14228553880) (lf 14228553880)) (node (lf 1126004373065261210) (lf 1080949680932519964) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 51133398278171) (lf 8855355991966666555450) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067229371) (lf 8707754990291166740488) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10478164998020239958042) (lf 1117002666804314147) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1450145) (lf 8043591156435308150824) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 9298239990318203011150) (lf 663585) (lf 663585)) (node (lf 3514795) (lf 8781596013080202592270) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 9298122862643030704144) (lf 57727112224777) (lf 57727112224777)) (node (lf 630797) (lf 8043681230626878980140) (lf 630797) (lf 630797)) (node (lf 13429788191944845393964) (lf 17248141326) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424565) (lf 1098968476816916516) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 106501) (lf 3227973) (lf 115462009143366) (lf 106501)) (node (lf 97318390243469) (lf 7822194189957278826520) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 8855419034664868462636) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 10805788698) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105864873607183) (lf 3277173) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 65424633258007) (lf 7600815248872875294748) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 9298122882434240004148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 1157555961956515948) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117659959279767) (lf 783713199668355102) (lf 117659959279767) (lf 117659959279767)) (node (lf 16980091061) (lf 7822239229252087496734) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 9298276008120105762874) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 9002749775282748817420) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52231030431771) (lf 1135026961187029027) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 7896125290236420390952) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 1135039055949430896) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 134150485868566) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261243017) (lf 3260747) (lf 135255500439656) (lf 110512261243017)) (node (lf 1360147563827027982) (lf 9297978751853001097240) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 5436448841) (lf 8855337970971087274030) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 1157554857613033508) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3244411) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 6863008536317934354460) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 8043681236124437119030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 9002641686692668473352) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50029859676187) (lf 900815587817930787) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 8043681222930297585694) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 981894678385999944) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634747998) (lf 8560235083095773691916) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270367) (lf 5829873768000938803216) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 8855220876281263800364) (lf 119310502125705) (lf 119310502125705)) (node (lf 136355549880520) (lf 9127862280) (lf 136355549880520) (lf 136355549880520)) (node (lf 3391773) (lf 108861986488346) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84671925944459) (lf 3318163) (lf 1071986461069115442) (lf 84671925944459)) (node (lf 7583703081) (lf 9298086838244058185752) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 7379517383576880857140) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 15570108449) (lf 16577896691) (lf 16577896691))) (node (node (lf 6493974569610265067656) (lf 3506559) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 8855355975473992138780) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1080963974583681078) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979499) (lf 9002749773083725561864) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073885339) (lf 900827140340645946) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 9298140884738121613342) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 9150666036628746534988) (lf 14967038159) (lf 14967038159)) (node (lf 3219847) (lf 127552879132686) (lf 3219847) (lf 3219847))) (node (node (lf 10773132750418740527108) (lf 819734305474789392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7181393999) (lf 7822239236948668891180) (lf 7181393999) (lf 7181393999)) (node (lf 137454927315179) (lf 9395511308) (lf 137454927315179) (lf 137454927315179)) (node (lf 3457325) (lf 11006263332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95118293082253) (lf 3228009) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230546) (lf 900818889976905780) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641320661) (lf 141302814277682) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47830836387863) (lf 963877532842246168) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 8043537107742221467678) (lf 4094124085) (lf 4094124085)) (node (lf 6107586587) (lf 8043708259921224646714) (lf 6107586587) (lf 6107586587)) (node (lf 1135045111048913114) (lf 8560235080896750436360) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 12684861595) (lf 109964250038344) (lf 12684861595) (lf 12684861595)) (node (lf 1630403) (lf 819747499614322728) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 9298122900026426048596) (lf 1827025) (lf 1827025)) (node (lf 3227913) (lf 9224416950041839468558) (lf 3227913) (lf 3227913))) (node (node (lf 11879653541) (lf 6641530511643681980440) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 7822338316140471222316) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 1157552657113350158) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424567) (lf 8707809048879858073636) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 22541666230281) (lf 3162439) (lf 134153707094086) (lf 22541666230281)) (node (lf 130304812884133) (lf 8043564126041450856472) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 1080958477025542188) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503521126143666798638) (lf 1157554856941944858) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639127) (lf 6862963500321660567580) (lf 12416639127) (lf 12416639127)) (node (lf 119311441748167) (lf 981883683269722164) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537855774774) (lf 1157562559026380908) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10330573028833030774806) (lf 981891931754414110) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9298010295745849426076) (lf 819742002056183838) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820749) (lf 9150503904843137646664) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245757) (lf 127552744914956) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664234464075638292494) (lf 1135039055815114787) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117661570228418) (lf 927833890671411240) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642313) (lf 141303082745889) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277079) (lf 9002902903167637831702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 109962438312073) (lf 3162451) (lf 135255768875116) (lf 109962438312073)) (node (lf 12819226767) (lf 9297996766251510611992) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 8855364992568851546158) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991730552880) (lf 1157560355171254308) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361898505) (lf 3375485) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639529) (lf 7527109337371195686940) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 918834387998048310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 7748272096877392019464) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50029859659787) (lf 900827139937992756) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819226783) (lf 918821193858514974) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 1135017065716875336) (lf 1826911) (lf 1826911)) (node (lf 115457138711701987074490430) (lf 82472901722126) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319071) (lf 702640715162943504) (lf 1319071) (lf 1319071)) (node (lf 1044953874766045382) (lf 7379508371979579588652) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117024664621220008) (lf 1157533965012746248) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3359007) (lf 130852219371546) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3473761) (lf 9076743949046417866822) (lf 42333143965709)) (node (lf 11879702673) (lf 9298113859841822457880) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 9297978767246163886132) (lf 185823505596499) (lf 185823505596499)) (node (lf 16577880275) (lf 15839010924) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252833928) (lf 711647908310794256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450035) (lf 927827293601644572) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368585) (lf 8043681238323460374586) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 115457848393736) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759242) (lf 1135014320964337722) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105535) (lf 7527046293573482151976) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 1117004866230616140) (lf 778329) (lf 778329)) (node (lf 3285391) (lf 135249460641806) (lf 3285391) (lf 3285391))) (node (node (lf 12080971941) (lf 7600959357463881646096) (lf 12080971941) (lf 12080971941)) (node (lf 1486246157188972620) (lf 7600896322462261133356) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 59930564993069) (lf 1157552656979132428) (lf 59930564993069) (lf 59930564993069)) (node (lf 3522863) (lf 129753378816036) (lf 3522863) (lf 3522863)))) (node (node (node (lf 774704907479523466) (lf 3244397) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11363464596172608782372) (lf 7526983236581629083676) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16443416787) (lf 8043699249423435006004) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028021) (lf 1044943976006484038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047977422454807) (lf 878301993364799516) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 8043735281518988918842) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 78074720927756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730843) (lf 1135019264605519907) (lf 121508719730843) (lf 121508719730843)) (node (lf 5704884229) (lf 8043618178033072422952) (lf 5704884229) (lf 5704884229)) (node (lf 1810641) (lf 1080980467258097748) (lf 1810641) (lf 1810641)) (node (lf 3195149) (lf 84672461881366) (lf 3195149) (lf 3195149))) (node (node (lf 11879653513) (lf 9297861658262689251352) (lf 11879653513) (lf 11879653513)) (node (lf 1062970472298815628) (lf 918828890439909420) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104396091565) (lf 1157559254183215118) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391803) (lf 9076843009546522525732) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 141839281766404) (lf 3440961) (lf 14093533234) (lf 141839281766404)) (node (lf 97318121808009) (lf 7895918115857467949080) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302181903) (lf 927836089694666796) (lf 5302181903) (lf 5302181903)) (node (lf 1080994218401956012) (lf 141297310908438) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 8855148809891132719132) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587207) (lf 9298086853637220974644) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004367540) (lf 1157552661676752978) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 118208171548823) (lf 954870333855924252) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 8043564129339985739806) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 963872583295090746) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019293) (lf 9224011624975863758860) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117414157133615939724) (lf 963886881576763476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 7527172394363048755240) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 1135024762298269782) (lf 1777825) (lf 1777825)) (node (lf 3211535) (lf 9076536757075279380502) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143287027277828) (lf 3342663) (lf 130855977467986) (lf 9740205143287027277828)) (node (lf 1062952877965025420) (lf 7822230218754297856024) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071978771065200782) (lf 8043591159733843034158) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 131407411798191) (lf 17248321572) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113811198828687) (lf 3424633) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388695) (lf 774704906270769180) (lf 16577388695) (lf 16577388695)) (node (lf 135804116164807) (lf 7822257256844736544822) (lf 135804116164807) (lf 135804116164807)) (node (lf 136356019716310) (lf 1157562559563251828) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 119307280507017) (lf 954870334661230632) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341883) (lf 7896044219945569435678) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 927851482857455688) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 137448349712396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014032031887) (lf 136347898544163) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259986953) (lf 9298140890235679752232) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098088) (lf 1157502079175065608) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473689) (lf 9003083047152732979222) (lf 3473689) (lf 3473689)))) (node (node (node (lf 106507) (lf 3342675) (lf 135256305746036) (lf 106507)) (node (lf 3288719405) (lf 9298059816646293913624) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 954858786970566702) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074449) (lf 13288128545) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907429036952849055752) (lf 3506557) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 9150422815860589019164) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 7896161326730020814902) (lf 5973401625) (lf 5973401625)) (node (lf 136905641238713) (lf 82472499068936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10404369013426366930954) (lf 1135014320561684532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1056831) (lf 7896161313535881281566) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 8043735291414593568844) (lf 8523604055) (lf 8523604055)) (node (lf 1056881) (lf 90169483231246) (lf 1056881) (lf 1056881))) (node (node (lf 417827) (lf 6862963493724590800912) (lf 417827) (lf 417827)) (node (lf 1044953874766045320) (lf 8043591158634331406380) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 893035) (lf 1098966828892192776) (lf 893035) (lf 893035)) (node (lf 3309861) (lf 1062934181702942746) (lf 3309861) (lf 3309861)))) (node (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 9003083080138081812562) (lf 81000834017453136196747268)) (node (lf 11879653521) (lf 9298140881439586730008) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895490) (lf 7896044232040197341236) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 68727597867061) (lf 16375513121) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12080873624) (lf 927820693310300176) (lf 12080873624) (lf 12080873624)) (node (lf 138001528610971) (lf 9150566931048665137180) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 7600977394952135344186) (lf 16711884953) (lf 16711884953)) (node (lf 13946297033705294348346) (lf 135249057988616) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1286173) (lf 963880284506996808) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 8043564134837543878696) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 9298140911126400680014) (lf 1056857) (lf 1056857)) (node (lf 3416479) (lf 8560181040999756775438) (lf 3416479) (lf 3416479))) (node (node (lf 1491112) (lf 8043708236831480463376) (lf 1491112) (lf 1491112)) (node (lf 1679437) (lf 7527172396562072010796) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 9529729038) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309875) (lf 891802890870865956) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 16375513138) (lf 2483101701)) (node (lf 59926403915789) (lf 6715371531134182948888) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330831) (lf 954857687458938924) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574827) (lf 1157560354231730198) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43433863667727) (lf 3506545) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443154597) (lf 6346436651858344083484) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003799) (lf 9298113875234985246772) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 1157559260223012968) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117658348617879) (lf 1080971123422527516) (lf 117658348617879) (lf 117658348617879)) (node (lf 16980091067) (lf 7896017198347805163550) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051418) (lf 981886981804605498) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 114852675792889672658419804) (lf 90169349013516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915351) (lf 1080981565829988387) (lf 52228882915351) (lf 52228882915351)) (node (lf 179225630408775) (lf 900812292907139112) (lf 179225630408775) (lf 179225630408775)) (node (lf 876579) (lf 1117012562812010586) (lf 876579) (lf 876579)) (node (lf 3440913) (lf 127553416003606) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 129757942218856) (lf 92919001391241)) (node (lf 61027123585039) (lf 7822239225953552613400) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465225) (lf 9297996778346138517550) (lf 5436465225) (lf 5436465225)) (node (lf 131957436039342) (lf 945846087204503585) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 927837191354318991) (lf 3539321) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655849) (lf 7527082315773431414812) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068439) (lf 837769594705231926) (lf 135804653068439) (lf 135804653068439)) (node (lf 135805928128694) (lf 76974940848136) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269787) (lf 918841537910636588) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 9297996769550045495326) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 963880279876485192) (lf 14832853149) (lf 14832853149)) (node (lf 69827243729007) (lf 8560181039900245147660) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843104910) (lf 6641512492847125954576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035271) (lf 6862972516317008347180) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 1157515273314795528) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277083) (lf 7748371185964799000602) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597722763) (lf 3359063) (lf 1071965570347876402) (lf 9597722763)) (node (lf 3288702993) (lf 918817895323631640) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1080959576537169966) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 14094180434) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 7600977378459460927516) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 963870384271835190) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 738665109035188232) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194837147) (lf 1135014320695902262) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 9298122870339612098590) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 8855419052257054507084) (lf 14967070935) (lf 14967070935)) (node (lf 3162371) (lf 9529868302) (lf 3162371) (lf 3162371))) (node (node (lf 10773132750418941878306) (lf 7379481334988652527632) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7181393997) (lf 7379517379178834346028) (lf 7181393997) (lf 7181393997)) (node (lf 16040960235) (lf 725157614727577612) (lf 16040960235) (lf 16040960235)) (node (lf 3506473) (lf 9224263834251578359834) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95118293049483) (lf 3342691) (lf 95118293049483) (lf 95118293049483)) (node (lf 1378131176279400482) (lf 6198817663272125448220) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 6241820755) (lf 7896107282434980642868) (lf 6241820755) (lf 6241820755)) (node (lf 1675405039931916340) (lf 17248993398) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14228553884) (lf 1135014318145765392) (lf 14228553884) (lf 14228553884)) (node (lf 137451571470490) (lf 1116978477951549468) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626206978075) (lf 9150503897146556252218) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163867) (lf 8781541966586139164680) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 85837127663781805736280076) (lf 1117002671837872200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 6863008542915004121128) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 1080977168723214414) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 9076743918260092289038) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218129416) (lf 1080943083862753296) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7315496973) (lf 9298059827641410191404) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091627) (lf 88520215904270) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506485) (lf 8781541981979301953572) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 303109) (lf 3260741) (lf 127556637229126) (lf 303109)) (node (lf 130304007577765) (lf 7895981166252251250712) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 9298140892434703007788) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 17248239642) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105864873598986) (lf 3309941) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11437260579666835947542) (lf 8043537106642709839900) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 103366625961301253300994070) (lf 963869284760207412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1684415537923154006) (lf 1157559260491448428) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1253401) (lf 878304192522305566) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 7896026205547059920926) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 1116994970625966138) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792886373586534460) (lf 9395650572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696838159) (lf 1135026965952036954) (lf 34636696838159) (lf 34636696838159)) (node (lf 963883583378350274) (lf 8043699242826365239336) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990851) (lf 1135043453995942008) (lf 1990851) (lf 1990851)) (node (lf 3162391) (lf 135249997512726) (lf 3162391) (lf 3162391)))) (node (node (node (lf 92369178460297) (lf 3293515) (lf 137454523727976) (lf 92369178460297)) (node (lf 11142328850567662002190) (lf 819738703521300504) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965261) (lf 900815591442022446) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 1157555957124677668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854093) (lf 3277179) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639449) (lf 8043600157037493141532) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 9298059833138968330294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 5534662808028219293704) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029725442059) (lf 927837185984806947) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325087) (lf 8043699237328807100446) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 1080973870188331080) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747966) (lf 8707809035685718540300) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270365) (lf 6346382602065745772560) (lf 270365) (lf 270365)) (node (lf 128106595147913) (lf 9297942734051098345516) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355549880488) (lf 17248092168) (lf 136355549880488) (lf 136355549880488)) (node (lf 3440925) (lf 115459056353306) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155085) (lf 3375457) (lf 1099009158747635762) (lf 1155085)) (node (lf 7583703057) (lf 927825094578389016) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 7527091336166825705524) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 15570575464) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674566190327676371080) (lf 3539327) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33539064487963) (lf 9298077833243826683932) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384969) (lf 1116992771602710582) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 9076536749378697986056) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008776331) (lf 918841538850160698) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564857) (lf 981871588641816606) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 9298239989218691383372) (lf 14967038111) (lf 14967038111)) (node (lf 3227907) (lf 129751902421006) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 7527109330774125920272) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107553803) (lf 819749698637578284) (lf 6107553803) (lf 6107553803)) (node (lf 1941613) (lf 10805673996) (lf 1941613) (lf 1941613)) (node (lf 3506477) (lf 108862657576996) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112710479126669) (lf 3260777) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 6715326497336932417564) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368595) (lf 7600977391653600460852) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576181) (lf 141303082745906) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447000599) (lf 878288799225069596) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 6862963501421172195358) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 9298086856935755857978) (lf 67626072694811) (lf 67626072694811)) (node (lf 1135045111048913082) (lf 9003056017858387312648) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 14832345243) (lf 963882483530252364) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 7379535391378320605224) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 963886876946251860) (lf 2105567) (lf 2105567)) (node (lf 3293449) (lf 8781713106670514438158) (lf 3293449) (lf 3293449))) (node (node (lf 12416524453) (lf 6862891440528599253016) (lf 12416524453) (lf 12416524453)) (node (lf 129757137731789) (lf 7896125292435443646508) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104127639725) (lf 1157554856136638478) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506487) (lf 8781596025174830497828) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 40133852274697) (lf 3211591) (lf 135253218738246) (lf 40133852274697)) (node (lf 130303739076749) (lf 6715425574329711493144) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491791) (lf 9298276000423524368428) (lf 131406606491791) (lf 131406606491791)) (node (lf 13503584176538449985582) (lf 1157559254988521498) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 113810124972175) (lf 3277175) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577405111) (lf 7527046286976412385308) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748119) (lf 1080962875072053300) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538391) (lf 1157559260625666158) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107210760) (lf 1080950779503992862) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 7379535385880762466334) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 9298077857433082495048) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180221) (lf 129751768203276) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614550765582) (lf 1135039060579942512) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 7896161319033439420456) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 141303619682337) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326231) (lf 9224263832052555104278) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900812294652559497) (lf 3195219) (lf 137454792163436) (lf 900812294652559497)) (node (lf 16040583343) (lf 837753102030815256) (lf 16040583343) (lf 16040583343)) (node (lf 7583965201) (lf 7896161322331974303790) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 409633) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 26939175837705) (lf 3391869) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639513) (lf 7600896313666168111132) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 7822347328837284118582) (lf 1777753) (lf 1777753)) (node (lf 136905775554777) (lf 8559928836122088685576) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738740763) (lf 918841538447507508) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 8043708244528061857822) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 8855365009061525962828) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 8559964868217642598414) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 6862900443329807499280) (lf 1319069) (lf 1319069)) (node (lf 972891882211819656) (lf 7527082324569524437036) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117024664621220008) (lf 1044923633363648520) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3408159) (lf 134150754304026) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3490145) (lf 9224317901636362715206) (lf 42334217707533)) (node (lf 16174686383) (lf 954846692342661144) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 819754096684089396) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 17248911468) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147990681) (lf 783705503086960656) (lf 12147990681) (lf 12147990681)) (node (lf 67623924949019) (lf 7896161312436369653788) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 8855337977568157040698) (lf 16711885013) (lf 16711885013)) (node (lf 69827243630651) (lf 127552476479496) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 981871590655615114) (lf 918844280247222307) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548473) (lf 7600833269868454576168) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 1135019264740130892) (lf 778321) (lf 778321)) (node (lf 3293443) (lf 137448483930126) (lf 3293443) (lf 3293443))) (node (node (lf 12081004709) (lf 7822320286348798918672) (lf 12081004709) (lf 12081004709)) (node (lf 1486237360290627594) (lf 7822257251347178405932) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 68727060930637) (lf 1157554856002420748) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 130852890460196) (lf 3162419) (lf 3162419)))) (node (node (node (lf 918820095555379338) (lf 3342701) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11363716799950966136882) (lf 7600770212876601507868) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443449557) (lf 9298077846437966217268) (lf 16443449557) (lf 16443449557)) (node (lf 136905641074869) (lf 1157552660871446598) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256777044239291973655) (lf 878304192388087836) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4094074909) (lf 6862972508620426952734) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 9298113878533520130106) (lf 121510733439131) (lf 121510733439131)) (node (lf 1130536563082215610) (lf 7748272099076415275020) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12684861581) (lf 1135019269370642508) (lf 12684861581) (lf 12684861581)) (node (lf 178126521466952) (lf 8855274917277769089064) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105565) (lf 1135023662786642004) (lf 2105565) (lf 2105565)) (node (lf 3244301) (lf 9224065673668950442006) (lf 3244301) (lf 3244301))) (node (node (lf 15637815465) (lf 6346391613663047041048) (lf 15637815465) (lf 15637815465)) (node (lf 129757137707148) (lf 7822347323339725979692) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057627309) (lf 1157515274254319638) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473723) (lf 9224416962136467374116) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p34783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3364664919b08fa3a3c333801723320e128cdc74b0e9a16da8ccc81b0eca07528c9c659213932be3e3881990aa206244cc74d0e9230ac302874b19ae33644a9836b19a6226216ecc2b12a60b746578cd38cb2166244cd107113132be3a58cd70e921d3466a859f16ea0dac6158605220e1d2c66b874919b2226674f8c5e8f571dbc3d542dd85ba1d3466a874b19ae167c5ba8c2b0e920dac30291070e96335c3a68cd50b3a32e42cf8b750b3616242c2857f09060f1c01a80ec85bb1d3461585d712a61d2430183e70b321d2c66b874d19aa167465c859f16ea16242cd8585078e00d451b84d3057e00cc4ea843f04ae06ec00c86630e92336439f857f06e20d9444c867918be0c0409087a30f4a1d9c3b487eb117e1e3c403827f0e2e1c4406383530a4e146402b82dd1572334c6578155030d22663a58cd709a60afc3a68cd5087e095c0dd86630b3a1d2466c873f1992147c09087a30f4a1ea43b387690eda21243c7885b115a11d4063856f0d6e00541c084890d3a20444588898a31f3a4c2798e869857175c3a58cd70e92336439f8c2b0392463c62f81df0cce0c0415c85f9050232f43f685230ed2230c38b518f9856464c8c7874b19ae1d3466a874919b2162473486651992452c30581d716ea16dc8cbc59f1cb146562ce8e58a327164c8c8c74b0e920a3c3424c2b8b261d2c66b874919b238846158c5f0d0a3a7e3338e689c431d343a485890afe0dbc1b2822307f2182a615c5cf0b26254c3a587491c421a0c8c98e9f20fe30aa710c5d10e9233642bf857706ca0d740728ab923220bb42878caf19a604e436e8e20a3271d2c66b874919b20dac1b286670522317a8c8c95322a1463e02b85d70e96335c3a68cd50e9233640e4821f17ae077c128830504261f543b587b91cd2199466480e301ca28dc55c81b9231b149c0b8518b802e0e048c4c5911022461e458886498571d3466a85890aee0dbc1ae860d0486109c61586171989461602583e0a307014c0b251818e9a1d242e78602a2ff11748bec0071086220c3ad477191621dc28bdc4a9073945e6029800aa2ef14bc0a98186a2eb16bc3684aa5a2ea0bec17b8aa4a2eb2a741828ac8873b0dd41ce5173a26605c28b8c35d0aee06ba8b7c151001545b60288080a2d315bc8b48738a2d715bc86e9169a246215a8a7c1bf229d459e1bb84b4a29f14bc8a751658ece458e3f58280a2c3449486f515f862e077a465c8cb119a22f28aec1bf061a0ccc1b9515b80de077a8accb330a15455e16081e6a2ab195c2cc51538bae0fda8a8c0510015453e2a8858c8ca71d342278652a29b15dc2bc8372a29714c41fc51498e9a194a8a3c80506a5451631a861c9667118c232865f0a1d2c06599808d01162c02599cb33011230ca892d12506a5450e0eb820aa2830cec0f4513f8b2e002a89ec05100f944ee32d86a6a2731dbc4315137859e42b616281e68f3342b43cc51358ed2229a899c56f0f6a230442c513191821f4a13ec32104f944be0df853900f6061a896c1df041544ae460884890bf1db442f856ea25315cc2115127855a1a541a990dd224b200c891c8cd1195447e45987989ff713d47fd427d85ea0ab41368353223e09f2890c8c10fd5447e3f588c11009447627186cea2370b7c501511986660cd40f447ad913a1eb288bc5d10c1144562d986d0941728343338a0aa2271744303511184c20c440eb8222a21f0704874858506e544360b882810f6e442e45487eca213196c2cc510783ae0c4414851058bee1662881c31104c20dca880c449078d43fe2e88598a1fb08fc31850fb859e077287cce451c820dca87bc2c501cd43d619982e8a1e70dd400550f1850643be0fb81dca1d7039c87580eea1db0b3c875c4e121d3070409650e790662102872c8551171438e18390da8f1322743c4473d8e82151c39e47fb919a1fea870c5d30b310e5e1ba8396a1bf1d042a5873ca1bb1d0439e50db8e86149c1a98171100a436646087b4a1af0d4c445888d101143564608886909f2334427483b919a20ea43dc8b110f5434e14781de9703219c2c8479d91061e725bfc74d0e962e045bb859d16fd43461bb800a904b215441247578eae001a3b0c0070ebf1d843af508ba1160e3a3c3c8b30f0d433e2e990cd8e9a18a2865c48b21930e4c863c45d218b207c459883e9067227441950c3870a430640887510e9f1d3c00347c9802e07523b2c7650f9142fe843883ca17b11cc22d5081800e42040ea50bb8cce199413890b9a15e116a422c855108942d685a8590a16f164422d90b590d642ce4418842a163117413990af908a21543f34ea588e63a92856c8b30fc1426e2c8909b04e542ae4358590a1531f7c853c8b10f854296851909b0b21428e13c82708ef722c43bd50a18b8e423a84fd073106542763a5874908fa1a0a84dc86b2133220c3f2509787c6001c419889d0ead425602780ac989b42341f24bb78e9a1d246268bb6a127215441b509187d60f8a847c3e3211b1d64419508ba0f220c2844c82f210f22c440850858e96129c3534c4d8e9a1d242f185e518992ede5db85df1769420e0e9800721031f0c458874ea0ff013c005507d86ca0d74174507b90ce41e6459881e8eb31d64434c8690b2141de2ca8593095211a283ac5e30bca3622839c89d10d141c60e3826ea0df16242c283950779) (ReplayFast.packedGroup 6 0x3946a54ab980d6002a4eac7491abe1d2c6ae86651a96039456c83070bae149c39f81b700ae05c43dd876d118e1c544c191510b7f1b4c3a48d5f0afe15dc1b2835d05da143c67986dd1aa512461b78365044511861b78365001610240eb803b00d6089a204c36f06ca089216ec167041a178402d80851bbd066e6de83a31b8101ee3a6874b0e921cfc66c8cd519ae102465c843b099e16742488a3703720afc2308bd704a2178431f88890ed21e94090807b00ae124451b8409197216241b8836f0032007c06e89d480f71d3466a8409197210ec3a58cd70b3a1d2466c846117ae178439f82510c7e222c3b5885d101222243b487a5110e1d9c3da807b05ba3a5c3338c5f092228dc15f81b916ea133c072811d03362ae2230c74d19aa1d2c66b84091972167416e874919b20dbc1b28c2b0cce317c2308cbd0bbe3a34112874d0e96075c2df4c2b892228dc03d874d19aa0b743a48cd90b1215fc74b85df197a30ac66284009857124451b84091972006400f919d13a912465ba874d19aa1d2c66b84091972167426782dd0e92336439f836f06ca367461580e301c2317c55c830105721aec24888a504521d9c0e4916298572dd43a58cd70e9230ac66c4d9d80f62dd43a68cd50e96335c16e874919b22f5c2f08e971857199c615407b8e9a1d2c20485b500f5331602b874d19aa1d2c66b840919721674267843b0e7e0afc35d88a70ed212440dc878f157201d44ea8257018d124602b874d19aa1d2c66b840919721674267874919b21cfc45584910bbe275403c8cbc80f7198c5ba874d19aa1d2c66b84091972167426782dd0e9233642c4857f1d1a17842ef8bd7197a100402b807900f6275455c8491057e0ae451b8c2b81c6317a5baccc90afe162416e840919720de41fb8cbc963b1d343a585b4881330ac65e8409003216241b8836f163a03748d489d4963b102400c85850b120efc5ba874d19aa1d2466c8c2b197a177c204801905ba16241b8836f00a2013c8b88e1d01b637dc58e89d50316022c7058cc5072a0452667c011070130ae16e85890afe0fda5bac953001512463a48cd9060e149c3a68cd5087e095c0dd874b19ae1cfc1b886bb114a229c3b387690f6a1e3c42d816f018615bc0978193010e45c458e446185ba254c1b7836512a2089a204c5890b0a11842cd83c70e9a33543a58cd708c2167c5ba859b05ba1d2466c873f1856367401a8033146e27540dc84d3087e469c65e85230bbe46a402b80c70f1e1e443c987690ed61db43d2885d111e047c2b7863b081233148378ccf0d5a124474c51a98e9a33543a48cd90bbe0b741b783651bbe017c1138bd6a34f1d3466a874b19ae11842cf8b750066275401a8a371b3a30ac16e85890afe0ff43a68cd5087e1d2c66b84d30372015c8d2c0c70c731e3c3b487a50241066e078874919b21cfc2bb837106ba149c183856f02de0d4c0cd812f035a2c72230c2dd0e9a33543a48cd90b1215fc31c85e10bbe2f5c65e840100ae01e403d89d5157206ec12b8527060e11843c687670f6a05c24a8c0730015118602b807913aa06ec230463985ba1d2c66b874d19aa1d2466c873f1b863a341db8c2b0c7222243b488a71b3a2544664866509961aea4a8c74b19ae0b746e18d9d1d1a0edc3a68cd5185618e444487690f963a0c1cf846b12a213142698a37006a2dd40f98017072246861c1919fa10e20726cec2bd057e2dd401a8a3692a30b746e18e8d076e1d3466a8c2b0c7222243b488a70f4a36743a58cd70e92336439f86bb0d72199c4a88c5f023e468231cc2dd0e9a335439f85890afe15dc31f8639086e10c421f860d197a33144ea8401019210a2615c25504ae2dd401989d492a303c434682dd0b0a15dc74683b71d0612ec2498cce88c310fc06342dd85ba30ac2eb874b19ae1d3466a874919b21cfc2c2857f0aee1814301846112a215842b284c50996134c6678cc9146e120c33180e101c62ae434283070caa1c5c25b88bf02461d9c8ce888713aa095c31f495188c21d243a58cd719b216142bf89510cc619942418cc892a30b742eb874b19ae1d3466a874919b21cfc2c4837106de254455c81b70a4e0c1c4558717069e0af415f88bf118e2dd451b87670eda221c3dd863f02e210ec21f80571972275401a80dc92a31d343a48c2b0c06181416e85d70e96335c66a873f12a21aec45288a7115a1d9c3b4876d117e22243d4919f146e06e40908019233a27548d1c257087e18fa8cfc74919b21cfc07080df1992317c28f919986021c5a4a8c2bf057228dc06f8c5e91570c1c29386bb0e2e2266452856d918222fa230c74b19ae22645ba82bd08aa1d343a48c2b0c06181416e8cd90e7e466466489511156118435d866718be15b48cf919d13aa00748d0c0e3146d46762c4837106de46728cfc74d0e9616dc6e0456d8e9a335412a874b19ae0af416e85d70e7e00640f987cb0f9a1da43b588890f4e18fc2b6843b087e048465c89d5006228da230c73f0e9233643a58cd705ba115444c8b75057a46646648c2b12a6131466784610b3122ae3a68cd504aa1d2c66b82bd0e9230ac301860505ba175c39f858906e20dbc45388ab0ed21dac44487cd0c7e07cc21f801913aa467603c80dca3331994265851f0d7611d489588a492a322643a687491856180c1f38605041a0b744a8874b19ae)) (q (ReplayFast.packedGroup 6 0x1e541de4cc582460442248c1cd19ae12446ac8cc51b3b07e40ee4cc599ae07342488d5908fa335c3a587490d0a19546978d9f1d060e8c6624d59851e038c01e81eb04ea11840058d53008238d40e28017210512463a687490c162dd414780e309222ae401c41cd99ae1d343a587490b1216142bf857706de0dac0e683bf1a86066c69b8d3b1ab22dd430185d1051e164c105909d171e14242cf918f1a6935662c28589077e35646a1874b0e920dbc1b5909f04160a3c345868508fa1954697419b83360eac6ce4d2f8aee16142598d591a5e46367418e8909163a626acc74d0e9234f42ef8d36839b1d343a58d590b6e16d41cf81cd2319367e2048d538e9a1d246a98d9f1b29463666b83eb1cbd07360f5874d0e961d243058b750c06083413a828f0b261a0c235918d1c5a07140e6518d838e458e71381cd802e07346578382a21b164c3414d5999ae1d242c48585078e43546ac910d213e463414780e322c6177c69e83791afd46363a481dd22c6177c2f184091841458e3a687491b2a10246a9509f8b1216141e3874d0e96427c7468d931a6e168c5d5510d86de0d741b2836b221e3a7c1ba86630e961d242bf85770416072414781df0d161a141cd847d0cae042403d822722a2015c286910d0a46458c2ef8e5ea2c71d343a58d9315da327c1598307108544363a587491b2e32846c88af105660bfc28d88429ab30dd41b7836b06ca3564105828f03be002c073806f044d35662c48585078e1d2c3a48d5d213e177c6cb8d3d14da2eb42ce8d58a1ab0dd43a687490b1215dc1b783650c162dd48c0828f04460e6483f8426a13f16242c283c70e963a346e183ab1a76167c5c74e9f8e961d2407080df0d153a4e3498d849bfb1d2c3a48d970d26361a6dec74b0e921a1407286829b3f178c6104d538e9a354a6cec3a51cfd35763a6874b0b7a364c5358bab1a6e168c6acc0231b81354e2ef85e51839350e3a6874b0b1216141df85b499ab0e1465781d28f2b1d343a582050b6d16fe3b7879483230dbc0c885bf0e92357c3a68d5906ca08a466a4d21831637d266bc19119ae16fc2044cd78b7e1d246af874d1ab233565fe85e11cbd0e2e1c582dda0f616420c8c74b1aba1d346ac81911732167c16e8e58967b0dbc1ae907f04850b763a5874d0b6e064616e805703921d2c6ae87491abe1d346ac873f03223484267843b0b3a2cf45fe81d71902199c18082b90d7645944524cc58e9a1d2c2da8e8c967b09442f08305042618fc3f5d0d50fa5064616e805703921d246af874d1ab2064400c803313ca06ec12b843f018e1e343b387d30fd632040eb8bfd0bc20c1410947eb832200d4527803313ca1d2c6ae87491abe199c662419185ba1d2c6ae87491abe064433386651902352c0eb80e50b120dc41b780850106013c06d419185ba015c0e4874b1aba1d246af858906e20dbc0c889e501b6013c3f58ad90106149c18381d719020ae4421c1b722191fae16e85bf0e92357c3a68d5900ea210a0c8c5bf0e92357c3a68d590322075c5fe85e1051e3a5a0c8c74d1ab210fc12b81bb05ba015c0e4874b1aba1d246af873f19020c0415c8cc5149e0a043f587ed0ece1da43c688050f6e030c1a98191231a2b620c8c0870e961d241b8817301c245c43458b3d0322387a662c74b1aba134c15c87491abe0c043a68d59087e095c0dd82dd00ae072439f857706e20d7414087eb0ece1e343d18805018604741a9808701e2065c0d88b3c85bb16fc1b78365044e0b72615c4d302410b7616e874d1ab216fc3a48d5f10872ff42f090d31d2d0b763a58d5d0e9a3564421859d1a42167c5cc8cc513ca16fc3a48d5f0cce19946408d4b03ae2ff416e8c2a998b16241b8836f00660372421c84318771d2c3a68bd783f616da421c3650b7e0dbc3a68d590e92357c74685e1044e2ff23f2c7e5108609bc349845893ab21942c849838b22427c1f045bf8e9635743a68d590e92182c2df8983222216dc8cb8b9893071d243a58d5d1abe32045ba8e9e89231d243a684910c1516fe3a6874b1aba356402b85bf003227545eb898319020ae45ba8e8f1b3e16742cf8d21173200cc01a89e5149e095c21f84d323492dd63a6874b0e921a142c986029307015c3a4874d0b7e00644ea85d70e96260c30185930ba21a0c5ba8c2b81ca2b624c1c0570e921d3430585bf003227545eb89830e9635746af8d5906e23a3c6cf859d0b3e34845cc8033006a002c4f28a4f00a2013c0378257057e45c470f8dfd15b2438c0c88b3c93ab1d2c6ae87491abe199c3328c811a9603940718ad9149e06dc293830702e2134c15f812111131ed446087a28b7f1d2c6ae87491abe16fc33389d5190116fe3a4874d0c16087c3a58d5d1ab20dbc1b58bd704162e642cf8e8f0c06164c2e886851d26222402885be97af1d243a6860b00ae175c6ac873f0b1215dc1b7835d0b36180c8c085d116ea2b6403a89e50376095c21f863f111e1db43c980c3010e090c2138c3b011a350a5bac7491abe1cfc2bf857706ca0d740db8527060e1c5c463876d0f7605bc09782ed0a1e33cc09c8d5291131d243a6860b0bae1d2c6ae8d5f1ab21cfc15e82550b3e222403a8ad90a4e0c1c45587170aca231431f88a78ed6222a444c74b1aba1d346ac859f04aa0af42eb873f13ca01fc21f863f11121da445386bb0996) (ReplayFast.packedGroup 6 0xdbc349807b020a2d642a4856f033a021c05c80d913dd06463a5874d1b260ae43a48d950cce1cfc45286bb0f46189c53587cd0e921d346ca874b1b26199c1378191100f38343e9c86b039906463a6826f0b120dc41b7812301ba27bc02e886b03211f362cd874b0e9a364c15c87491b2a199c183852704de0dbc1b58dd11086048c0e48da7041607b45d54627857206dc269811c84df1d243a68d950e96364c02b8e1f14d606e426982bf04de189c8c8426f8e921d346ca874b1b2609bc64f866723322d6470f8a6b057e134c02b873f06d60d7407880f300f60aa434686b7114a1d9c3da87a50c4e2bb23d2c1b90a4e38b2313c74d1346002c3a4874d1b2a1d2c6c9826f193e199c0378071183a182c66b81cd226509be3a6874b04de16dc31347518f4e22343e6462784de1f4c3a68bab0b1216141e3801903ce189c3318750892306e424847518e961d346c98e1f14d6134c0dc873f06d60d743d2906f0d1a0aa2313c74d04de2eac8cc8b590e96364c70f8a6b057e134c0dc836b06ca0a443d281c902421d443d386270ed630743e6824d03dd1f4e70f803d1ab9189e3a681e723322d6470f8a6b1346087c3e980f51b0a1a942cc874d03ca2eac3a58d931c3e29ac15f84d300ae268c59e800b0c4e01ac0398d6f13de335c216801d04a645c23e9c7490e9a36547068e9f0e16382a3d2c74d23322d643a58d931c3e29ac15f84d303721d246ca89a30e7e0d941ae80f1023a002c3d280510ed20ba44038d1305f60c941a98253049a27bc0358c1c84df0dac137910706ca0a440fc8c3b03921f4a3a8c36b06ba0aa403d80f31c1a38243598e0e84df07ac13a874d23322d643a58d931c3e29ac15f84d303721d246ca873f06d60d74331828f039a0f9c84f826f01e601ec154868d0caa1adc45287671b7a3a4a137c74b0e9a364c15f84d3037226843a48d950e7e04747038dff0f461ea400b8cd50ece1db40e9851f109222b43e184750d6e1d4422a868d0fbe313c137509f839a198c3a5874d1b26387c53582bf09a606e43a48d95134603c408e800b0f4601c43b38e9395da149c183909e989f1d2c3a68d930b0a15dc70784b71d251f4e3a4874d1b2a3074182919916b21d2c6c98e1f14d60afc26981b900ae268c39f85890b0a0f1c69b819b073246740f08c4f065a091c1a988050ece1f4c1098d5319ae4354005519d8e921d346ca830523322d643a58d931c3e29ac15f84d303721cfc03d81e901e60ca48ce89ef049e007c8d3c353023e201c8d2c8a90f4946762c4837106de028406d51999ab21d344d1800aa3232bb42938e2d111204728c7c80706a535661b8804f1ab1463636e8d8aa2e306e48d251638f4a22a43c7515b9afa039464f4e9f8e961d346c98e1f14d60afc26981b900ae1d246ca8e0d023a199433387a31afa327c3b380e50f6a38b45764e1f80ae1d343a48d9513461cfc2c4857f0016013c0288e9f15da06dc29383071c5a1eec3b688c72286387c38b91530399450e3a4874d1b2a1d2c6c986650cce35f40718c9e8ff322bc14d876f8ede1fe23f8c8cd0fe1387e3a6837122e22d641b2835d1c3e04cc1748d129d3f1d243a68d950e96364c0708e9f00e201bc6be8cd70c16307433291338bca3a5a86ac7490e9a365439f85890afe15dc1b8886b00ae01cc038804f00a201b460e8aed22e227bc1fb83050a4e2d6421e90d51b16143c2e88604a1ab06dc09a854302df44cc0b7509f8e7e16242bf87b5117e38b438b80570bae1002837c2bf0d6e04844568e9d90c21ea274ace4b07463962746ce8d084618a2746c74d048218aa741c10921d138b618381709b3f199c8cc4d2f8eda06e43d4812096eb1d343a587490d06164c302499386de0dac8a1489b8ade030c3de885c90d71624433c57f07f121962b788118f4a22a442d47e588d603a23dec76b0f211d7644288cd0f791d560ac800a8cf3028c00545a18b9e18aa248c121111205c2204c8b31135073620484910e921d2c345828f0db609d40e68cd70e9a1a0c2c986550cae196430185a11d32427c74e8e350f2a048c00b80e9001619e48c786e320de18a474a85c90b22219443387510eaa1f0c44d81d303d6079c24282930d391b8e1b8839d021e028c0a591708cf316242c28577096646346bb83bd06f234ba2d0c74d0e9210243a586830b26180c345828f1b3e335a248c74b0e92165c341440999ae1d343a485850aee11ac23e840906ea16544d189a90c06177c7418e891cee465c2598e990916264a204c46b039a1d343a4836f06ca1244204860b16ea43541068275051e038c111839f0db6002c035803703d6458a204c491039a335c2d08d530cf2464420446db838a071c716467999ae073424885a11aa619e46ce84088b4311f42358e891cee071c3ca8e8d232e3a6484f81230016168432b86791d3a039c8c7839f0eba0e0c40887510fbe20f4432845908b6164424286e30db637f4139475d802a005c6ef915b1c6916868cb8e99038e1d343a5874923221a142cc8e3504ea170400b859110ca21ac3a8875d0f8620443f281d3070616846c95197838e1d2c3a486550d4e1aa43428485052609d422c90af04dd463e2c4837106de0e6401c8069013603623adc75b000d427e7058e7706d60d741548e99052a01ea841c74b0d5135660289170892307342c485850922))) (q (q (ReplayFast.packedGroup 6 0x15fc24189cd1afd27be0cd8b1d016e1d243a58d971a7a16744d484a90016221c70449cd8e9226a41bc8a8d1abd1dae32e908483371d242c4876b0e9a1d2c2c283bf1a7a16d40cd476b816e1d243a58d970ed6167469e85890b0a166c1de476b8e921d2c6cb89ef0ed627bc4e6874914d627c40dd8019153221843d4874b1b2e2a9c5d68035185629b2553c1eb23352a663a489ef139a095400c874b1b2e1f3c1028bad057a07c2535c9ef00321d243a58d9706e216241b780d9006600c45d68a6d057a1d2454c8d5f0e96365c26980571352002c034806b15e230842928a6a95331d244d48a8d80da002a2b2c0190e921d2c6cb80b706e216241b785650ac610fc21b89f11abe0364019803100f201dc02b8bad14da308457882bd14d70c0c2484255816e1d2412a8257175a00cc4f849ef8e9a1d2c4e682050b7927363a485770b1237d473f8423080e35c24dec7491ae202dc62886170e9235c43a68c510c5e02346fd49a3911e264e4308792917f095c21f80c2914b1d2c35348878e923564028804f16b6348470d48678a16386c27a8d908ed70af415f8bad006a29b235bc76b0f2a1d2435b82130e96365c05b85890b0a0ef43dfd1951a791dae35b82130e9216242c2876b078a066c69e476b8d6e084c6a1476799b21ab43e646b78fa6073403982518e9226a40054213839a1f4c02b837522a243cc038806d042607343a485890afe0d941ae82e907ee34643b487bf0ed9084e33180b70e961cfc1b7836b10ce2bbc55389bd04a20c142f081bb087e1adc45f88c50ece1dac3c688870faa031c8d182130032166c2cf81c904162a62433c1cd0cc61cfc2c4857f036e0c1c8a988058a4e38b44028716909312a408744cb8e9a1d242658cd68f9b1d246fe87cd1b0d201e29383070e2e05b4402c8c70f7721843dd47ed8caa16623e6c0f71c1d09be1378aeb159604fc546426f84de2cc409a8d0e8f7f1d2432b86f88edb385c73982df1c8906763a4819c8ed31d242bf85770a1e142c2e8865f0ded1ade3a48af10e7e15fc2bb87170e221464369850f15d51a4e86b863e8a9302dc3a58d170b3e2e12137c13902662d5a0c8c191137a01844e6419180ba017c55340b784de1f4c1b2826f0afe0dc43a680b715da06440c387491b2a268c005916f098a45dc6898e971b161b74753819d8ba21bea0c8c74d016e2bb43a48d950e96364c332866722b502de13787490e9a36543a58d930b120dc41b7836b06ca0d7405b80f10322037488789ef14d6067466b805d1b4e00745d581cd1bc2199c64f91110997182c6a98dde833b1624137886683231d243a68d95060e149c3a58d930032132c6be8549032229ac2698692832315243a4874d1b2a0c1c29381b704de1d2c6c9873f0b1215fc1b783652286038c64f816d0f6e1eec3b4876d0fda231c0c887170392175c114819c8a9302dc078826f0e9a16242bf857706e20d7409781ad16b204cc09a8d131b16143c28586f30de215245359143213a37841fc83ed19ad132e05b80f10e921d346ca83070a4e1d2c6c9873f0afe15dc1b8835d0cca132c35b812f035a2d6409a8d8b0a1e142c36984550e261ed646186278ed2189a35bc74b0e9a364c3a48d950cca0c1c29381b704de1cfc2c4857f02da1eec3b688c70e2e0fe466b81cd07e23782349c1b7057e0484444816c8c4f212c23a45498e9a0d742bb80b701e20dc40d68b591346161407a80f31b0a01ec22f84b70d4a166205bc0b70ece22fc3da87490e9a365418385270e7e15242eb87150da61d243a68d95060e149c0db857f0aee0d941ae816d05d604bc689850f2319152613785890afe10043a687491b2a02dc3b38cd70f6a149c0db826f06de0d947168061044e3072262c5d70b1215fc1b78365044e06761fe8d5319ad064633382b9050102f62c28c3b078d02e60db8170816f1d340db874b1b261e8c05b8a6b09a60afc08e40b78e9a02dc64f88a50e96364c3a4836b06ba02e48a180e31c1a35f426580bd056601ec15486550d0502f61b591431c1a0d743a5874d1b261cfc35b868d055201ec8c98c4e817309bc3a6858906e20dbc05c89ef0246037205cc74b0e9a364c3138d85098a21643df87491b2a149c0db826f0e7e06441a082b300f604140918b590a9215bc0cf80bd0172369a0c8c8a50e9a02dc64f874b1b26189c6c284c50322216440287bf0e9236541838527036e09bc39f836506ba0d4c8a181230d6e1a4c03d810516b21524192856f1a260ba409787cd033a02f46d341918e9a0d3c129824f175630743a5874d1b261cfc8a1812303221aea313c74d016e327c45288050e92365418381b704de1d2c6c9873f0b120dc41b7810702122d6403d82b306520d4c8a1812301c603746be89ef0996094c12786bb175630740c8c59b132502de40287bf0f461d243a68d95060e06dc137874b1b261cfc2c4837106de199c15c862714d606442ae84c5099e361469b8807020e04245ac807b06520d4c0cf808701b227bc05b8848900f09bc40340b78e9a16141b5834304a602dc5d5819f006a2d6408390e890931d343a58d930322133c69b84c51b0a15743d1862714d60ae440287bf0e92365418381b704de1cfc6e8810702122d6403d832906a6067c12980bb175600d46d347cd90b21efc3a4874d1b2a149c0db826f0e96364c39f858906e2) (ReplayFast.packedGroup 6 0x1caa394c7490e511c9e3a487268787070c1e14bb5862e44ba3e5c8a90f9520361a9856f227220325d9c17302c5200e4018352975b0d4c407880c975706840554b85883a0e72040c04f019202025bfc1a12305221e2e1903e9103014c4434837891620da215c59120e62202212c42b0aea10925acc04d168b0fac8504b418afe16241fb8df707d61d9a3cac7951a8526f62e489bc919b22143ecc8cd0fb12cf60e390b0906f13cc86448298dd2439441b47598b921cbc3ac41078e92041a408c81110561d244144b1789260e4a581cb170116274a578c74b0e9234e436b8d3095df1acc34d489f9106227a3e4c1c50f9122de44188b695db2bb473749ef8e9627bc5bf4aed9ca6122c7254273838e09ca3e1c591230e1f0a565c4f309f23862433c74b016e363c2cf8ba880f7219c415874900f6219c36c8cd0954f1d343a480b71b121b646844a998c3a22d44104a8d8e9a1d42437c74910de20ac68386d71a0922d644e888090df1d244378d028eb31ba43ac88b493e3071c84d49ef8b3e33823afc591000e1d7c43649e9834204524eec393103f001c40f88b30ea5273685a845c937b1cbc30f48a589260a546604887834202c2437cd810db2360a435c86f0b21219e3a4807b19561b5c656482b8dc21b740104829902235a436c8d6690231d2467a8cf90dae33da3e8c74919ae33c436b8cea8f9b2ed43098bb28f7f2f8c36c8c168c33186430b80b68f531d345a28b410c2a2c0a3c9cd511a9e17845fc47918b2241ec1c7476799ae1d343a48d3f0c262fcc2f08d4080db35643a68749187a2d046b6808913d201b40358d3f0bca30123a8cc331a4e185469246e39602277235bc1b70576048231ec01f049e016c8b8463984c603622b2c12901d90f0e229826b01b50f061e085830785132e18d872a898b1d1c31e443b88a203621b8c6810a661ca213dc749059a19f43664255860e1c52128c5cf0c61067626380f5023905c60dd805d0a4a05c20cdc1b70606016c0b8419986c60d84226807701b9065e3a1851f0cd21c5a096c65906ee11f42334105857e134c2b78811023900860828021009e0942082c57f0b120fe408241078cb61bda082c0210e9226a41b8857f06de0d946af8105044e3084265806115e245e40c34105816e1d246af8437020a1d2c6cb874d06de0d942eb860b0446041c4f8812d006608243df412d8e921d2c6cb80b70e9a2eb42db859f0259041e08280190042021c3a4874b1b2e02dc39f81bb04ae03143c9879110c2223444787a7234616742cf8aa71a7904163a4874b1b2e02dc1b885890b0a0dbc1b280dd13e221ac6af8107044e04141e38d3d0b3a04b61f68ddc820f1d246af8c2100be132a082c59b0e9221ac6af858906de0dc406e89f10376008404380b70e7e175c8d1888f10c21e4c1f688be817b06ec15f84d30c720312018c769033900866f6819b0e9226a43a583710b1216142bb836f06d60d740108197076e036c4f88031025a02f40d78107020a33643568dfd1b9602d48a88de2817b1d245ad8021033616241b78371032e0edc06d89f1011635c41ca836b0b0a00c40968115011231440f0919a806300c435b85850afe0dac1b280bd09060a4407640bd8e921d2c6cb8a6d09a60afc0cd8021032e0edc05b858906de0dc406d89f1087e095c0dd859b0e7e15dc0cc80f122f604743d48861111e02f20ccc7490b120dbc1b8819b0042065c1db80db13e215dc1ae81b116b602240458c511ae20e546c387d101ea1f346d68cd9003a07845d64197804200c40cd87490e96365c05b83710aee0dbc1b5835d032e167c5d6820b006600d44f88a6d033206c45ad8089011631446b881e1072a1d9a0ccc0b700620dbc1b5820b03361d2401989f104aa159400c874b1b2e00d453684d3057e45c4262873f037604843d48861111e18ec30686b713520d941ae800b033207844de8291072a1b8c0734199848607a20cbc0310d6e3a3c719874906d60d941488e7504f23282010c19b070e1d243a58d97016e34f421d859d099e00841d6882b111a1e9c58e8d9b032e29b415f8120832f1d240cb8ca1016e1d2c6cb8d3d0b3a008458e8d9b1b8210ec267819b070e0eb441488a910b61cfc1b8857706ba048c07180df036238246bf8af116b60664290856e832f008405b87490e96365c69e859d163a37040188d9b0d6e3a3c719843b099e066c1c383ad105622343d3882d10c2202c4d4873f06e216242bb836f06ba0ae413d812114da048c00581b11c12221c5ad819701b20d4c12b89f0817b18f4306842680431d2469e80310e961d341b8858906de0dac00c80db13e200845d685b5041500c63a4874b1b2e26a405b83710b1215fc2bb836f0062036c4f88751017a34f458e859d1bea02d46ee89ef22a2219c74340bd8b1200c405e488b83c233623e8c65d11491d466db803183921d243a58d97016e00644e682550fa200cc0188bad14da167c15e8a990372134c3a881208fa31d243a58d97016e1f442cf81f91759131602b84c48fa31d244f881bb139a159412a801903921d2c6cb80b70e7e2a34306863d11162244446880f0f4e1f4454c8aa7975a00d453682bf18552a6615e81f2951b0dbc1ae81f9048607924e6c9cd14d707e401d49cd8e9234f41b8858906de03644e689ef83361d244d489ef073527363a486b70b0a)) (q (ReplayFast.packedGroup 6 0x2ee62d08e648f9b30143e68bb8980b18643a68c050c2a301a546ce950e9a2a3430c8c350c2630da8fac59110323a5400a8380a3e70e04398d19f071d16863a685a08d6b095c21f83070a4e06dc463888f0e2a1c5c31d863f0d6a1cc41a951f1858e1b3a8f7c25d22a203628f6c1bb10b2215c3de91a5018a0d3c09051eb814e479a8f4c20303cd2cee12f864e95af2cec0998ad6a3cf0cf40d751e58c6a441c2f551e38cbe141c23351e18d66169a6c2cd850161477e20283e0a3bb069c11e80b08f07019c3c18838a3b71c4c8ecc56d228d435614990d4a3af0fac1c283e323ab11ac2758466a3a70a4c0f351d1890a473e2358464a39b09640ed51cb8a0e440a73ac20d1ce9472614a8272a38f0ddc8a851c586ee45e28e1c2d1189d4706188825906e546fe37f86f70a5a450a8dec5d3047e18aa8ddc6b30b5546e632b86810df946de2398670a36b1acc33651b384ca193a8d8c20903b946be86a81dca35b043426d84b2a357048c07651a989160e428d1c445073146760fd81e4a24b449439d519b8756333a8cccd8b1181465623584eb08b5464610483b70b71463622c9187873e12141cd517789d6440c24290a08a0712a48bd839b0886140a8bac3eb0709140e1cd91030766140a8b9c757218220cc683515ba1321d6a8a9c3390485452e28a8384a2870c543965139858e1b32899c413075e0e62897c65f08c9449e1c08caf03a1447632f83af0766140c8818467094a11e42c6511588f6119a683c39f1a0d443e22784dd0779140e27e85030b19441e43d89d4a207197c23450ef819601f2872d0870701438e22c8841107a20cc84383e11ace0dfa86dc39f073143068608380a1af080c14e81e682f305e40ae50d584ea41c2862c0110ead42ee222864ea16b439c22d50af8c6a16a2854c23b214707fc0f2417b82be06fc0bd858ca1130f8437dd08907011be637d85930df10b7616e90a1880a0e4a84fc00f0ec142763e083529a0b3414450509b85ba0e42842c3eb130541ee2dc85b505a21364366507389d61172837c7fd228d3a9e16a815c9d3f09e48384e9387460e42747cd190e753a1e064803a9cff0a3c6ce4e7583d6076a719c29303d6079a716c1f903b1387e359866e9c3737846fb4e199a0a1642707d0c508b138360808e0b8f3a1d6a704c0110ec1381e3f390709bff06840544dfd83d207940d38dfb85860aa26f0c2e51bc137de32b8df58ba61bfa142c28521dd378e22680da9bc30b9c1b94ddd89ce03b26e8c28903bd372e11d8dc183ea07926dec66f10ba1f7a6d6c33b0361333e1f58cce9b4f02d40324d9f873e0e426cdc3a50721365e2228d969a0f341c1cc4d9784d245226cac1ed001e07426c9c3e51b171214201839c9b1313d41cc839b080612141f290e71181220602981a111023616055823901b9360e0f581e49afb13ac37e4d6f848207926b6c4591ad342bc8384d67873e357620183989ab309044404d53816a00343ab877f00c9350e83890a903a935060f5822b03c934fe00981d09a6f2e04204869a9a63174c693c37522a9349623984589a43048c0744d1990be235268bc7db0ec5344e0b980829a0f100c1f04d05908a116267cd0e707c533de22c90bf07092ece0288bb299ab0dd48a84cc187de0f82656c3e121120dfa64fc27316671fa441c48c189ea1172459c407072522c631d88ab914e2162454c45d09d61bfa44ec32b224d22560db91728c7b10f431e410583720412402c1b71009210e17f884291271d0c455488d86ee2cca441c1b721b521f60e390ba900f06dc4034873836e438a35bc4cd0d6d06760dc819c84ab1d0c12a48618e8a367a42ac74b22e920b61649102901f1d2c88a46bb8e8a1aea35cc7450d7105b60db816c8e731d0439c473b8e821cea39ac7410e691cde3a087368e231d0c38841d1838a07420eac1c503a9074e0e281d2839f07140e740c78376031a061c1bb018518fe3a3863e824306e4090411b8372046a08ec1b9023904660dc8118823f06e408f47138e861c4a38bc7430e2d1c3e3a1870e8e2b1d0c38a463b8e8e18ea3eec80f0fb92006430882c8f8321843e040079002001a3f4c8010fd11ece40087b28f3f20043cf478390021e0a3bcc8010ef11ec642a87b08f0321543c0477790aa1dda3edc88d0fb51f5644687d490a322a4428484b9152212a3fac8a90fe9214e46088528ffb23043fe4871910622523d7c8830f5d21b644e887c8eff22743bf4863916621ca3b9c8b30ee52176458889290b722c4438459190da16422b7c8630add216642e856e90af216c2b7480b90b215ba404c8570add0d4e40583528ec720241a940078ec6001a3a9c753000d03160dd80c498a3071c8514271838e09c20cfc1b5033d221e2e4888686e31d241b84c4f8e964472265c749099518e60e186388877070c21d41978602065a45fc1bb117d30f63a391a2986706fc8bb4c2b8892452a60ec2c9220d03760e180dc81af070c06b40d58386035206dc1c301b503660e180d8830f06fc0c341b1837a06c20d6c1bd035919463a686508c9f1d34327464d8e9a1932325c74d0c9511961bb846488c70ddc231439b86ea0e6a1ccc3750731119e1bb846688d30ddc234472d8e921cb2368c74b0da11b3e3a586ce8d9b1d2c36646cb8e961b2a364c74b0d9106ae0de81aa835f06f40d7472b8e92) (q (ReplayFast.packedGroup 6 0x15dc1b2835d00162e0c21380530baa2e9e17486f89707174c739499d8afe0d940278053030d118601881f903b611840ee497b8082002a433c1551ce51c262cd8e948e0f07e401e45e79316171c1f5859d073e166c2f3859121260f7420183991d29179e018874d0b1215fc1fb897a82ab00c43a6873f0b1215fc2bb86d310ce02dc4c585c50bce1b6436b87070e1226745c184cf07ee353c4bd8ced0a1e16440aa815b025e424c56a8b390a9a06dc84783dd008e10bc0b74b8380621d343a585890afe0fdc6aa499d87d6262a2f3c7490e9a219c4ce898b0b8a275443d83eb0bcd2c76242845c90cf219c0188e5f0b3a177c58e86d90da60d941ae82eb00621d2c2c4857f07ee33ba58ec0310b1215fc1fb8cd68d2f1cbc34b48678b3a00c43a587490b1215fc433898b0bc60fdc6ad49ef89e6394a433c867131700c472f48678e961d244d285cd07d620ae88385ec8fa7075c112410783c2076a018c0310b9e27bc08383750fa6002a0e6c017070900c60e68107006216242bb8427014a43ca3b4c3ab1b6d00c686d803086ff07e40ed4107820e3a54018410780620e7c58e4031806239643ca810707ce30ec3a6874b0b6a0edc2db81eb0e921da42e08605041a0dfa3b4c10707ce30ec71381c52315152600b912686ff36dc7138011224d041e3a5874d0b6e30ec0f587490c16180c10685c11c4e07143e1920480f742fc22c403180621da4433898b020e07345c1807b06fe39cc0f0854886ff262c083837f0e9a1d2c3a486a90cba18147398549183a39a4729874b0e9213cc43e8d0b0cce343203dcb8300621da4433898b020e0dfc3a6874b0e9239a45d386a90cba1814739882b00f6394c136887d183a152243ec74b0e92326464d887d19392e9e0e681e110ce00c43b4898b020e2e0c2a48e72970700c43b488671316041c2bf85770a120ddc32e85989317071c3a5874906ca0d7416a82eb05d2196c37a86a70d5213ac2838485052642c4729486786de0dac1b2835d21f11da601881cd0e9615fc2bb836f06ca0d742c985cf0ba21aa412181e105d639cc2a48509238a1da21bfd1930e961d2432a868308d6394c8cb8e4480631d2c3a4886706fe174401886570dee1bd4341868505aa13ac23582751c8a42e4138403190ce0dfc2e884550e9616142bf836506ba39bc73486b3090627bc239898b22a200c21bfc37f1ce5219e1bf8e731ca6174432f87490dee0d941ae86f50a0e0ba23b6c5cf0b3115263b685488fa71d343a4860500e6180a2a4c5491056219a3b6c74d0e961d243b6882b0dae344468a859f17051db63a48aa70eda167c5d386d916f91db63a587491b1a1b64685437f86fe1b4c2cd81cd06de0d74737876d1cd2337c1218e65240633841ba907f0fa533862c485850779337e2cd85890b0a0ef48c083e70b9e1d3431484030b9a0dbc1b5836506ba10746f69185106643e44d3c1c710d11db62e681cd0e9a1db43978e650b9e18a420182411bda012c4d38af1838e39124d3c5cd0e9a1d244c183e70c051db6359874b134e42ac5c0889f10c61a6471985aa86ff1b4c3a5876d06fe173c7328e6f24061acc69d437f8eda0dfc1ba86d30e9615fc2bb8e6f13de1acc69d866515e127be3a687490b1215fc1fc86028edb39a48c986d30afe15dc1b2835d0a121db417589ee8edb1b4c1b2835d05d620ac3a4876c93df1d2466e8d350db234ca3b6cce50dae338a1bfc6d30b3607341b7836b06ca0d7469c8e6f1cd2173417590f913de071c3b689d5210e0dfc66f821f1bb60fb48fa4cdf86ca0d74175857f0aee38848c9850917652dd60e28017102127be3a6874b19c2339466f869113de0784651437f8e9a1d243058b7507ce11ac1bf4d399cde1b4c3a5874906ca0d743598d391a761b641758ce0a3ef47dc31d51839c1e0e4a841c825071d343e15481e68dd322dc3744acb80921d82408d189070516861ba8598839b48242d081cd1cc91e46737876b0a11084e2b6880a839b1b4c90087910b420dac1b2835d1022480c0e681e91cd20aa45658e210522084a408c35d06ca0dac1b790f90da60bac90087910e961d242bf85770ed6420c35385091ca60a4c24284f3154e2cf422e88470fd241c413a881123f61a1473448118c2a481a109c6d306ea15fc2bb836b06ba0aa410984a908d219968a8850e84270084369836506ba0bac3a585890b0a15fc2bb84830a12199430c8811084e2dfc1094acb98761b4c1b2835d05d616242c2857f0aee07940fc83c707320e6c213810b095214248c182138eda2b2c68741cda4021e441ba8599039a17e410952098f220dd490085990ba239ca725c68308d6465a621c4f308b9308e3528e4a8ccb19946114c29a1d203b2611cc231885199633286691851481e36c8c4a9b4f010c6d35205802e07426a9c0431aa5308e3338c22a40739cc3978e6ea4031d343a485930c0a180c3c883750b1215fc900403185d200c2900c95107f147fe3078590a3fb448c86e51fb8e9600846c786670cca47e685c907090fb1b6443e4e4b86d60d741544a8d90c616aa3c8c5a11cca2a343a6874b0b6a0e7c61d8e4b080a172c71381c50f211de63bc88268f9b1d343e651f7914e234a697c4051c9530e60fc81e4986f46940904c359a5e0d4a5dcc5d122a92a365dc85850b120ef42d0857708422a32602c6131871) (ReplayFast.packedGroup 6 0x1e54029870909d6058416a898b0b8e0e2c1b7836b06ca0d746778767219e100c1f0883521321da48e490f88e130e2c3a5806d00421b6c3ca805306de0d9401882270b1215fc1fe80411316171c3c9850719de0f8c41a90b30ece346c3848e530cae116c22e848f1d491d9e2c48577084e37b44c588670ecd1e561b783650062089c2c4857f07fa262c83e8e1719de1d363a687490f2a1ea45518cec8f531d343a48ad70bc22ce40998ad48f2b2f6c54f813315f101c672984f51c2d0086010805100e20544739461994e22bec09c8af682a30e2c3a4857f0aee0d941ae8709016f197c3c840719cca013c1b7835d048616242bb842700a21d2c03887a91bda062c70b4071881637b2036c74b016e262c1c580310b1215fc2bb836f06ca0d7436d8585133a0544619815300e201bc285865f0e12109c1218e171cca1f3430c806d1681186630c8bb70f2905463a4836506ba1be40a882e88f2b1d3430c8c0480db1d240c5806d0bc22d0a3c8c50b174d1dae06480388e9703c42bb835d036206b402985848db700847394665918e1eec0b64585a1e60e2a05bc5890afe00c44c583f7016d055632f8708804300c42c4857f07ee1e5436d802119ae1cbc2c28e9880430e2c36983750afe15dc6778665071633bc01886db06ea008427c8cf0804300c41c581550db61d343a585b5076e370c0088795073e16dc0f585cd06d60d9461d8e3500423a643b58e891cee34bc43e8e9680433474018874b0e921cbc2c889d50042363c40c90a70f860e0c0e98b831d2d161636d838b00621dac74485851a5e39da36dc7950b1215fc018838b02aa0fdc05b872f0e9a1d2c2da839f076e1b4c2bb8c3b0f2238f46d7876b07d6333c2848e310db6206427991ff1a9d02de05b8cd68f23055461d85890afe00c41c583f70da615dc1b783650fa208943c887938e9a1d243c98bf9182e177c60a487d852209e443e47d1838a1e542c4857f006205541fb874d0e9616d41cf874907d6335c64c86d7103247fc6ab4793841a1d343a490750f251e564ca898b07d61f442c4857f00620e2c1fb86d30e9215dc737876b0a121e5472947d18e961d340aa85b70b6a0e2c3e8898b0b1215fc01883f7073e17343a483eb19ae26544be8d5b0d221a3c2c88cbb1a9a20640f08395193218bc71b49a5838a46224cac7d106de262c1f587031cd216242bf803107ee335c36b86d30aee0d941128793232614223e8cc3b02a91e562798d508b0b00c474484f30afe1b4c2bb85090b120fdc3a485851d2e120c2398d471af635e467786d9163a33f20aac0311cbe05543ca91931cd105561c587950ed639640aa85cd0e961d243818e6f0d6626945c090ab10c621c42d591b503d609d40ee80310e961d241b78365044a389c0e58c1e8f2b00c472f89ef0afe1b4c2bb85090b9a00c42c48e5309e62c7455387950bbe0fdc3e8479587161d244ca83eb10d220cc85590b30f2a0f72697c74b0e9219547254d1d806234ba4f7c57f0da615dc284803113de347472f4d2f838e39da68ec0310b1215fc1fe8cef1a39347e422845a9a3b00c41b78365044e1e4a58ec38b06ea0d941ae915105d91e562018b1d07390e2e3ca838b1cb1346e32d87089757014c5d54d159a1a04cc5744d13895211a2688c787012533c68a88e1c8fa31d2466b8d510db21f423c9c74d0e921e4a677c3eb00620fb46ef47c3838a199c3e181d299c713d422d4ce1809a0f9266fd08d07b9326600b8380885710ac4de4c6d88e60e0a611d0ab183742648384bfb80a2344a5f3c383195e48125c3c17301dd02de05b85df00412e0e13a846b0d15273624789cc96632c9c58980f714052bb636b8b309547178c2f08cf0939316242bf803107ed21be2e389828ecf00c42c4857f06de0d9411383fd1bb60fbc3b38e6490cf102c73247698e12196c73745a7880e422c8c2438b82aa262c2c4857f00620fdc2c2859b077a1da473483eb00621d343a5874906de0d9468d8d1f1a3a169c333859f17ce0e2c63647698062397c0aa859b00621d343a587490b1216142bf836f06ca1da41fb83bd07d6346c68e8be70b3e08945c381d70d0a196443347698b3616242c283bd0ed1219e2c2857f0aee0d941ae86550cae12cc5768e730a120bac437476982aa00c42c4857f07ee0fac2d3c74d0e92346c2f08d1e87171f4c5c3416f8d1e0e2a0aac74d0b1215dc0aa886702de174c746416f82aa05bc2c485770842399469780310e9a1d2c6b586351cbd05560aa85a71ce51cfe8a882268b4f169c2e990cd083a100c4c5836f06d60d941ae90f91bda171c0e3804b2109169e732898b02de0e7c3a5874d0c6a266c6ae85c710d22e0445a8863228a35042d3470986ea4382230c2951a6d05be3b4816f073e1c241ba839902aa1d342c4857708c200e439f80c9084e2e0c315473f86de162406c85e78136002a267c68d0e7111860b7839f0e120dd41cc85e709d605542c48039014247bc66f416f873e1c241ba84611846079c017836506de00c4112870906ea179c275859d099e05542c4857f19be04bc64c916f227a0ff40b78e5f1c4e083c6ed416f816e15043a687490e7e306c4e48aa317f614640dd843d060e01740b74c998e92326266fc3650e920d741748c998df239ca611c39f0e120e6c1cc85e702aa0424611874906ea166427580310b12))))) (q (q (q (ReplayFast.packedGroup 6 0x387e40e885b1ab6071c10f81e511da07ac0fa85a90b5618cc1f090f921a6403c359901115f30a8c0f4491b838e4024806900b15f2246a70ed19d1ab5239e0e38f4f200a40342068d5b000a3c5c383839f071e20843c48e1d1db202d44738093088610a41158573233a0f1270ecd5b03f200dc0ee837f0596079460a8d5b03f2008470dc33903cd385e0fc919d03ba0dfc535c1e70672238e16080208e0f356c0e3870714d63b62383c0b5074a238a21dd0ad006e10ec3834985878e0e6a49cce170816101c827493788d603b248fc52d0e55246e31a8984806338b4160803091bf24e4044891e91bb237c48d891511b9237e49b88df011e239a49bc089122a24da70bcf63080a3d82702c1fb1bdb0b1c0f34de1800647ca6efc25d014203626edc3a30701370e86987289b5f11cc6024d8d8df21bfc32b872c9ad7097c8a44d4f87da0e024d0c55723cd2456046808b1229266e1098712931f0014001858f211125363b98813070523b60ef82c903b51fde22d81511c3d11c61d5838080cb363420183611ab6071c2f58ed908e23d3c3fb900b1b5e083418c821b1e2e035405a88ed129a079c4718005000607ac0fd80650ca6177c475494d838e356c2f58ed9073e0e6480283a7201207ec6c747f79ad636340e384711e9e1fdc6ad821d1aba17ac20186050c12112c4368407200921b61cc839d09ae0f1a416c0b500511fde0e385cf08164032238c1c71ab617ac6c684031b6e4034238900b1aba079c0f58d970fee1014802839d038e40346ad821d201220b42f58ed908060d84436858309ae19441cc860b200a0f9c6a7486d890a071c8048d5b043a40342f5840306c221b443c8825072240141cc88752202182a43ac44f0ca121b66ad821d105a000c2d486330c160f9c1c0482d8806305400281c70b1e204c40a8863106616a431986050c16164c2e883e7202610141f184f3200a401c1cc839d094a112426b882d06e51fde0e38d5b0bd611c46b5900a8bd707e46c744718bae071c6db900d1b1a0d7c1b08d5b0006163c76c8d8f03d607ec6cb90090c9a42bc31a887910ea25344b488250eee211443688b5005200ac21981e90456186c2a5832b1b86263c1c884d7200a11c414581df041a0c5c10d85eb121a017478b4471931e253415881c71c8638fc80786d11336268426990110532129c3fb900710be11c422c4dc3838e121434a90110d5e1ab432a84e30da136de12081e89b1b079c0e38d8d2016356c6cb81e91b6e3c5c10d8dae9b6f071c6ad81f91db207ac1158793201a09047a780b51aa936be6e88d5a9b2f071c6ad81fb201207e41d58ed89b1f076c18881dc9b1b356c10e8dd087c3356c10e80050b1e20844198d6b0c160f9c1f04d6b9ab6087418a81de9abb07ec0f343ff8882109a1fdc3ff0afa0fea6adc1c5038e3f526abc6a90d5e13643684d55800a000c04980290f0b1dc43c24d4f800634ee1d28380934325344d08691133534e6167810c9a5f13cc6974d3787460e0a69ac17502b934ce10281e490ef227c43b4d2f87ca3476873845c99ef47c4350859899e3163c66783eb102a20cc8c24cef8a560fe2676c33b0216155c0d84cd78676156421284270362110c085839a995f000c4128777071e00a420180b3015930ee130830b05e11e4e0e3858f03d607ec80491450f2642ba618c1fb0b7530be0fd81da983f070c0e081f9006d30560e38e40980b0e1485f845a97cf12348644bb785d605725d3c1c3038200da5c1c6050c0e0c5429b872896871114312825f0ca12d061d185a916730e3c4128878963b1824302844b0ca12bee2c7800d0ea52be6227864a95ef040c1c9879f104d1df631586311b2e0792032c06500521dcc3be4af1866e154c0ad81ac95af173427c83e495ab005c5f34ac9a2721a8487f4aa78d4644e2551c5d322a915a62b085670ad21b6419391da94e312ac32e8464901f0b4440749ef898e04724e4d1310421269605780ad0aae042c19d80530359188e26b84e5022117ce2f986230c9d267632789958e56174c8aa872c931705fc073497d89620e72444c889023921f627386d090cf190431448358c8218b2416c52b0a62119a3e8c08300fe098c06d47cd88f61f0e07780e9059643a23c8c6410c0d1d9e101874d853e079a010c02123811d26010911c8a07008428146f38042386a0bdc02102f51b6e0108de08b1b00848a74589804220b22bfc02122b90dce010858c85e300841b942ef85de0d54178457789160e321c5cd1516a90dbe09a8ac886cb30bc61886d718590d7640c889682a3211444b40b7802e0e0c65781d280e316a473a85ea806307e40f340218db60e2c1ba800b02a2013c677838b06ea002c0a88053016e16641b783650062013c113899d13162724010807122f641dc05186f30e9a385a038c38b06ea002c0a8805306de0d94018804f044e262c4e4857f00e102de3a4857f0aee0d941ae80b682a30e2c1ba800b0082262c2e38589219e0544578840319aa376c1f789828b1316241c58cd50ecd16261c580210b1215dc213917b06ba1d242bf83650f2100860108e048f53153419891688f2b0cc439d4793916a21d23b4c47319ed16164d28384804300842c2474b9702218c8574709a2461cea1b5cad3166e04cc67540718aee142c038879280db141c0af402180da1d2c02080210db6) (ReplayFast.packedGroup 6 0x2aa490c04b1bd101b60368bb6909306f40e0884892371af43424005800a173466f482b8e0620aa48ace49074a36ca486c11d234a463a444c33f0682222405c48eb860e1c4a473d15b04e5238e1d583a31b75237e10090ad007d23762238dde91b30b248ab48cd8b260c4418a860881670eac3598383016616aa43ac21f03bd1e4e1db83988e0f101c4ee465385820772326c40d0c5b0e8c1c7461d8b96477a2f4c257087e131225ec2bf09a6047c8b180c4897312f42b984b88b1f0dd422184228877137426a839a86e3087410b82f0845f085410d82f080cb01940f28d5b239a08ba11ac459045b42fc1c1406b862a0dc2032cd97038e01948068d5b03f23b640fd900903d601ac80590af233602ce40c887880d7071c0358d9700ca40346ad81fb201207e40f5800301663c5c1f6898f0702100c409839910da218c22485a90c262602059c0b3009e43cc03540b3838e365c032900d1ab607e40fa80b31e9e102c4c783e707da3c5c10f823503be182c2e88315087608b406d443b810a14ec6e1406580d602cc032862f083a071c2018f4f1ab607e476c843b2016365c6784065847e019221dcd5b00d6173c6cb81c703f23b640f580b3080610747a782351e2e02d46aa822b0c5508d66ad80b3043e181c1f3898e816701ac6ad823503ea07ec1f080b3086f21d48d1865087c3194c8d191488167071c6ad823503f23b646cb863303d607ec80485a910f220640018777005202cc84986430b9e356c03583750b32365c0fc81fb000a071c001858f07020f9c436840307da0f9478b821f010a077c8b6860906263ecc33b853b09ea1ca432f9006846b079412f822f83ca079c19c8d5b038e363c11a81dc80e3097c5a18875073101ae6ad807100d608bc11e8c38857b1c6437b422f845e356c03881f90bd60af40f3422f9ab601c403583e1045e08e461c422f9ab601c40fc806b045e08f40f243e19ab617ac038422f9ab601c40fc806b038e43e40188227019207be856803680e301ac6ad8c1503de07ec8ce823d047201c42db8e05045d01c66ad81ef233a08ac0e38ed907c201c480690050b1e18cc2028a99071d07be0e38ed907c207bc038900d200a10141e08962845f363c1784065845e078403241ef838e07bc805840300e240340359005071e2074410885b116a356c0e38437201207ec8ce81db03ba363c0f3823d04b208d221bc58f215e35048a241ef8806071c038900d1db240146ad858f03de18cc22283e1071e208445a861d045646746e0865087c301ac0e390051ab630541cf83a71b2e40246188d8f086d07be0e38ed9200a07bc1cf83a71b2e16e480441ef8806071c802838f07c207bc6ad8bd7038e01c4806806b20120f044b4896d0b3e2484117823d126a18544b941ef838e40142018de1071e207442d8d5b00d630543588437201216ac0f581db043e07ba21bc1fb233a38140ed823d04b20bc215ecd5b038e08bc0ed81dd042e08d616090f8845f356c0e381f503ee43e206ac2410c5d025e04c800a80e3071c76c90051ab601ac120919d20120e9c0f281eb0c1a021c00183c1126a01c44098381012e03542d48879195e013c0f7c3ed1e2d035621b824b0c76233411a4097838e356c120919d23364022038c1c7200a356c0358241233a40241d381e503d6000c83c877310c60e3c01485a9080602cc31990950c5a173c1fd900b07d6257a035c06b1ab6305403881f906fe30e40f381dd047e238a038cd5b012e01ac0e3900500e2076c0fd83c100e2356c0ed81c71db207ec80483a703d63d3c2c7892b01aa0e3c40e885b0b5218cc2d383e70bc6402c2e7860681ab071c2038f4e80e3071c76c8f4f1ab6305410a80d500e2036c8048451088e0e9c203896281ab071c76c81c71ab6086c10a80d521f208fc70f8f89043e000c0f281e903d6365c19d82a311ba40442018b17103a07bc3b8802883df071c6ad823f03ca07ec0f4829306760a8c48a90110efa124c2ca8af722a2062c7d940d7891a116204bc06b1ab6025c6c780d51b96071c03590f9047e079206ad0f11ab5025e0e390051e9e3c5c6ad806b182a025c06a870703f60f0206acdcb01a9025e0fc837f1872372c0ee823f08760082035c1c71e9e40146ad900d081a025c03581ef045a18e41bf80d6845b1144223896283df356c60a81c7073e0e8c80481fb1c2e0f0c2dc406b9ab630540e3807120120e8c60a8d5b00e202cc0e38f4f201a10340028003071e2074410877110b621ec3c48093045a08bc035821f06fe076c76c81eb005101c60fd8e1703b60f0c10a85b908a2036a035c1c72016356c8068e431c7e07142c790090c6a42bc03885a503d60f9c15e81db041a085403a806b0bd219344868969060e11448c787d10f9600640f74097838e356c04b8ed906fe071c7a79005201a103404b8ed91ab6239c0fc803b073e0e3c41088b5182a385c804858f043e0854805864d123618d48a288eb088608ac214855911bd025e47381c7200a360c1d28096820f05cc0ae40978456071c7a7900d081a356c002838f103a20843b88789012e041c10f82152016090c3c98e1a820f356c08381e70312071c00181eb0056045c0868f89031603cc7d988d922a1360e47381c71e9e4014806840d1c3a360a70fc2a103d1360e0e39009074e0e3c40e885b201a387c8058d83215d)) (q (ReplayFast.packedGroup 6 0x153435b872d0d9a203c68a868d19ba149c26887a88d6f070451d81bf158606f459481b30cc619fc33e8cfd1a2a1484266899a8bc306f40df82298e8209ba0f9c3231ca61ccc38581c1147606fc56181c313b606f4594816f0b0e0da40d983630b020db41a99147231e264c74e8c350ada1f2c66e8d1916fa007435b8cfd16a61cb43688d150b3616b4293825503e634240e4843f0bc2031c5f18057045134661918e530e661c2c0e189db02de388468c843f1a11394e0de8b29037e38de198826e8e6706fc1918ac3037a2ca41b1858105fe0c1c63487331a2934660e08a3b037e2b0c0e189db037a2ca42c381b306a6451c74e856d186a33744078b5319fa14842668e37101930d674e84d11c792d4e331867b1a2a149c389470b8386276c129825716fa3884684432382de070c0de81b3037e0d94385813305f2270c191855d0ace158426684d109a62d2459a8b53123a09bc5748b07175a094c12b8af51c862d42583c587037a0aec15b8af5162219fc4074ae98b0e0da40de88d711921ce434686cd0cc619ec729491d837a06fc193826e864706f43858133037e0c8c57a826f06ca0aec0e181bd0266270c17c81b30e820c9c61a4323837a1c2c09981c313860d940b781b3037e0d8c2c08ae906460d0415882bf056e2c645a98b111c422d4421f826f0be61a343518b4d0a8e1ce446a885f0daa1cce33e872c8be706f40df813304de070c4e1843f05f2161c1b481b304f61b3c89c86d516aa1be42cd86631d521c4c46288c7114e217c39985e886471c2c09981bd0be60c8c1908b0703c22c622f9c70b02662ba40e181bd138605bc0d981bf06c6162c2c0836d123a093c12482570c322c1c5a885f30c9e390c3068625166a2cfc1378d8d087a152c395873b0daa3462729c71316a9392e09081711c8b006c8604e438b160db42d891489c7b007c0904ae9837a1d1c3a28b511c422d4a48ec1bd0e1604cc48e83630b1616041b68ae90e8e1d0c5a8899d16a92ba638581bd0266070c4e182f9036606fc2c5858106a61eec0b883f706d52b9e246845c8e1706fc1b1858103821c2c574872d15ce38ce33e867b01d530d600e825318692b9e0df836d0b161c2c574836515ce0afc2698e3322922b942c083630e561cb432b86ff0ba638ee7318e570c6a3972719c1bf15ce1d142c083630e561cb433181bd150a0c940e189bb121606cc2c5836d0b362a8c35d864f115e2b9412b8bad05ee0bd45508ab30fa616da385c1bd037e2a1419283650e020bec7198ae7057e134c37c870a9c6f063c08e470b8e8606fc0e189bb037a2a140b781b30b160db474d826f0a9a1c2c2cd914915ca095c31a91248e1706f40df8a850a9a1d0c0e189bb036638dc5728257087e2eb440688af0e161aea71bc1bd037e2a142a68743038626ec0d9858b06da193c306873b11a2235446b9135175a1aec124870b1556217c312843315b538ce17d87430e0206f40df8a85064a070c4dd836502de161c1b481b30b160db437c826f1d3638cc8a486cf0da23a44572868d0cc618d412b8737119e235c2b68bad0e260adc28f8ab31c6b19fc5704e3382de06fc0e189bb12d2373400f801d159a16cc54b4969838607044b485b3006d38c601f801d1b9938b642b849990a21262713c1c3037a26fc12b8b2a9c3b06f40df8b2d026a2b1a1b7c1bd037e0dba3dfc1bd037e07044fb813514051c0e573813316a51b56099852716a90d960de81bf0382282409989f882df16041b186d30e56070c0de81bf0b160db40e0826f0e8238146f08b2913b634345618a3b0a9a149c70e816f049e095c12982490f7e34245be8365236645242d785b10c4a342c66e8cf509a6007c21e808b23d905be0df8ac30b020d8c369872b1a1a149c18381bd1652153419881c11476070c4ed87410366162c1b68e2706a62eb446b88af21ba1a347168d092292166c0b78d0b0b5a337421e84d1101905be0df8ac30b020d8c369872b1a1a149c36a81bd165215340e08a3b0386276c3a08c1503661a3c2698d0310be1aec21e84330e0633740b78cf5072a3a02716c1b3175a22440e08a3b0386276c2c38369087e17a4406859b09a61b3c6854e27837a2ca42a68331038228ec0e189db0e82161c1b481b305760ac415f82b716fa32ac6858c691c42342421f8e270d9e355434686a319fa437468184c11a31389e2cd85b3098a337444784d110bd38862c5836d0b5e452270ec58106c61b4c39581bd037e09bc7028de1158634341838b290a9a0cc40e189db0e82162c1b6860d0c9e342430a8257087e0d940e08a3b0386276c0de8b2903660db41ad8243010e386c65581e116fa007415d80c50f7a1d8a70dc0f3056242740cf4e05837a06fc37086d9071537860de81bf0dae0dbe1b78b2e9053172c02682df09f22b5c3978828930b110c4c24ddf8a9e12d26e1c1b9036a123407e4d978746426a6c7ce7904f238ea6c1c52f030d356e085855703593556166867f0da1350613180dc9a7f13842414d3b8092001a678c2a71b6d110e1cd84430739176e2ed867099bf196c2e886fe995f174432b87190df92f5e0088d3a976f09d454cc46b01dd164e2c98683059a1a224c7c38107960e3a4c0c5c313a925ce43488b5228925b61078d3e92d3070c0e0803892c7170c8f2495f800236ba49ac39f03d616ea495c1c3037a) (q (ReplayFast.packedGroup 6 0x1c0a34ec681037a06fc6558b13026a2ad2340c1bd037e058470a46358806313230ac5cf0c8218aa2f0c1c3037a17822f4c2570c75178600480aa8bbf095c21f88b08ad31cbc34e4137837a06fc0b081371c2913c610481da88031af42da433f8d7a16da191cd1d07c507ce2e2882a82df05bc36e86d916ad05be5768b28826f161c1b481c3037a06cc0df83630b0207040b781f3026e04fc09c89f3136a0c8c543874704ae10fc278833f0c1a09bc3e983270e561cec54588cf11a6448c28c82fb0ada229c4048713098a134c331859b0da22a221fecc3710ad0cfe0df81f3026e04fc0de813906462a1c0b783630b16160419f872d15161be474d85df07ee29f219fc4f1037e07cc09b813f038606f409c89b506462a1c21f82570e8e07044f9816f0366198c19f8a8b0a320bec38988c710be13342698a81151219fc53a826f056e15a219fc66309e206fc0f98137027e070c0de8139136a0c8c543843f0e8e07044f981b3067e19f43408a8915020afc269851510ae44d435d859b1c750cfe2c0836309e206fc0f98137027e070c0de8139136a0c8c54382570e8e07044f9816f0366162c1b6835b14ea0bd415b826f064e0d4c5d6899311ae1cec30a8a730486021c45f805707fa089c53e805f0c310c8e0f981bd037e1ea40f98137027e04e419f8323037a06fc47b858b06da193c3998a8b0a321d0c0e189b5038227cc0b781b30ade1eac2008a7b003e17845448e21007e1be46e645e1837a07040df89f3057e0482200c33f037a06fc0e189b5038227cc3868e43151229bc15f801d02410cfe0de81c1037e27cc26884d314f61c345444323826e06f40f9813f027206fc47b858b06da193c3998a8b05f61d0c30681c3136a07044f9816f0366157c219843d14fe29ec312870d04de29cc544832704920afc892413783e605bc0e181bd036606fc1b1858b0b020db43df8323122e29e44df85e10802387415f81370abe10fc2198b2b1646193c312899d0c1a09bc57f836f065e09241839124826f07cc3df84011c3a134c15f85e1037a06fc1918a790a36070c4df81b304de15042b787ab026e38f43858b1f003a390c579413783e61efc2008e1d09a606cc0de81bf064629e428d85e104de150442f888f118e23542b782bf026e070c4df816f182a0d8c2c08b2b0e16006c3b085e90c6a18343e9873b0e6a1cac19f86b30e260dba2f4d1ff0bd118d60de81c3064626fc0f987bf037e29e42008e1d057e134c2f0851b036609bc2a0856f0e16006c595885f026e05bc60a83630b0218d43958d8d0b821d7a31ac1bd037e09bc1b786f90d6a18d4750470b8f560482278c4f103e510062f081bd064607cc0df87a508021c2c3d4c54104dd10060de8323037e29e40f987bf0b0e0da426684c709a22c945938b1f04de1c3471384010f521b3c3688d550d4619ec5868b1306de0c0415b832b11051ea63868e27037a1e940e189bf0b3616cc579801d0576031c3c787cb03e110060de81c3137e06fc53c858b0b02015c02e840116411c362c5836d0e191e960de81c3137e162c1b6843f087a2cac58f870d8b5a4522385c1f3037a06fc1918a790a36070c4df87bf0366162c1b6885f101615bc46390d90f561c2c59591491c4216b45798b1f057638f2385c1f3037a06fc1918a79026e146c3df816f06c6162c2c0870b0cc61cb41b782550bbe2c843d2805708011c2e0de81c3137e06fc53c8c1506c616044758b2f0e5a19f458682b705fe38f4725432383e606fc1b1858103820c8c396870b1c663872385c1bf03e604d43858ac50a8606f413787410b020d8c191872d0cc61efc15f84d30e1a1ea471d470d838606fc4dc8ac5087e06cc2c585810b361aec456885f0a2e0fdc55e43238f52070c0df81f3026a26e43858ac5087e095c0de826f0e820c8c2a187bf02de06cc1b786f90a323a6c75086351d22243470e82bf09a6203442f870d115a1aea486c1c3037e26e44b48dcd003e007455d85b315211ea60e181bf03e604d44dc870b158a10fc12b81bd04de1d0419185430f7e05bc2c3836903660d8c2c0860d0e76234c46a88a7098a166c3e9872b06de146442f84d31c3a1ea436847d386c616042e98d8c8f53198c467856d11aa06cc0df85190e26217c18084cd155a19fc560470b837a06fc13787410646070c0f98135137223fc2a187bf02de162c1b681c10c9e4524306859b0e661cec1b786f911a2235446b85191d3644d43858e1d1c4216b47188a908e17070c0df89b903660afc26986bb10be1c342198bad157e09243128aa8864706fc0de8e3683e706f40df8323165238dc0df8323158606f4594895b0b160db43858d090c9e1ccc68a83070a4e18340e08a3b03e6342c26982bf0bc2070c4ed816f036609bc2a6873b11aa235c42f8bad0866092467a862518591e562a687948e670d8c2c089948e1707041918a3b03e6342c26982bf0bc206fc56181c313b606f459481b306c60db412b843f1ca6065417f830302d231a45f19171003a1f4c5be4195832a10fc12b880d06a605ac4c98e9d117e062c08e419584ae065235bc25709a60afc18386b7032b06540c7890c8d6f0c1c293843f04ae134c15f880d031a04120f9c5e10646070451d81bf1586070c4ed81bd165205bc2c3836903660d8c2c0873303e60aec15b8b7d18d23884684826f087e) (ReplayFast.packedGroup 6 0x1d1c3a1882b16aa17ec2fe8b37010a01746cc416b838606f434080b90266270c12b882b026e06fc12786190bfe2cdc2fe86d507160be42eb816f04aa231c3dd8170826306f434080b902660be41b281b3037e0d8c2c081310aba158426684d309a22d2435a8b35160e09bc5d68ae90da6381433d8728826306f434080b902660d9409b85d7037e04c415882bf056e2c6435a8b1104de05a41c586d50df2381412a88c7117a448c0b58547169a1a8c39985f3105505ae0e181bd0d0202e409989c30366217c21f873910561a343994169826e161c1b1858104f619f466f87288263070c0de8681017204cc4e182f906ca04dc2eb8587036606fc2c58763175a451c1a988a71192436474e8c35166a04c40b58169101a1b54292836b024217ec00c882b078e166c34941698d0202e409981bd05f204dc2eb855b032a18ec4158169038606f434080b90266270c09b81bf0bfa066c30c4195810e06f434080b9026615e42c5860d081e109c59f416b836602e417c914702622eb446487630f7a070c0de86810266270c09b85d7037e05ac061855b00b6017430c836b0c0205a61c5816f0e2904c60e181bd0d0202e409989c305f204dc2eb81bf087210fc1b5882b0bfe186402d89c881731a0409b81c3037a06cc0df858b06da07045948a3b13b604c405c8169039e1ad43a284d304de0cc40ca8d0906a2166c328860d0c7a33d45a18c2d049202243b187db046d18f60d98681037a2ca40e189db038228ec0e786b50e8a134c0b48131037e04dc1378331032a34242a680b90bae10cc045816b049e2f8c2fe838b0a4e217c463871682d71d8c40687bd02d6030a2fbc65b21fd159e293871686a31d142eb88930d76343445785fd175a093c5f141cf82d202e409881c313b6070451d8681026e175c2c383690366394c0e78da10da2166c3498d0910aa16b45be803f003a371a0e7c6811ca605a405c81310386276c0e08a3b037a2ca409b85d7036606fc1378741039e342412b8195175a158426688c919fa1c5c33d8d0c839f06f40df8681026e256c65787a504dd05a605c81310386276c0e08a3b037a2ca434081370bae06cc0df8351057e0adc35a8c6904de15340b4867d0cfe0e2c67e8527099a1c5c40288c700b6017442f8be306d610fc2ff8d0882d3070451d82bf0d6a0ac434e82bb16fa0d3c4ad81370b0e0da41b1858110aa2b246848729039e0e2a05cc1c11476256c09b858706c6160433181691a1a1ca405c82b1057e1a7456486b48173070c4ed80b917c6093c0988681036617dc2b3856103361eec72983528bef04dc1b185810cc605a468687290ba2256c2c385f70a4233f4241865f0b3117de0e189db038228ec05c8be30c7a337402d824f0cc604c40de8b290d02161c0d9819b09221edc3dd801d234a2df408e880f031a1ad43a2835282d3070c4ed80b917c6016c12781c1147606f459486810a4e05a435a84d3057e21cc0c6888882d3198c0e189db01722f8c12781cf1a121d0c09881c114761a042c3836903661b4472988550b5a2df466e82bb186a0d4a05cc6630262070c4ed81c1147606f45948681026e161c1b4816907161d0c29385f7069e094c12b8b7d1a1221542ff86b519d6134c21c805d017222543db818f234a04722fbc1690716070c4ed81bd165204dc2bc858b039e34242ff8ceb087201742fb87bd0186021c044808b185a33d431284268bef070c4ed813702d20e2c0e78d090bfe33ac09887b902e1073e29387430386276c0e08a3b037a2ca434081370bae161c1b481b3037e1adc21f86b50da2394c2cd8c3d111e224445389930f962df44078cdd04de13442a6885882d304c40e189db026e17f43008d0919d6017429281690f7202e20b4c1c313b610fc12b81370bae15e42c587bd114e22fc31d8087081618342138cf482631a040de8b290262070c4ed81c1147604dc1a4834b060605a417f830717c631a468685fd1a1217dc00e81cf16fa198c60e45f78386276c21f81c1147604dc2eb8587018e45c44c984cd09a6223c67e86b50c7e166c6aa41cf97c604dc2fb8c690386276c0e08a3b12b6305400e801b16fa1d840eb87c7039e166433b8e3884271c5c21c82128d27095c21f8692932b06fc0e189bb15861a0409b824f04ae2a842fe882a92d317ec6f048ab887e22ac61e47358d02243409b8caf0cc6175c0de81bf038209bc71981bd037e29e41988543038626e43df858706d207041b78de10a321c3c45e88c52246229c39c873b0d1a1834367859b187a2b142d785ad0e6a2a42486c137195e198c34085d70b0e0da40e181bd037e070409c813f136a27cc13786e10a820c9c4588a8b05f61c4445e88c52246229c39c873b0d1a1834367859b187a2a1c2d785ad0e6a29ba458c1c1037e38ca441c1bd037e1a041378a85064a0d9433181b305b2381416f867d15660adc8a3912104fd20ae0de81bf15ca04cc5a84733837a06fc340826f0b0e0da43678365026e070c0e086410b5e16b401f87d30e66007401189e08fa706f40df8a9702662bd23d2c70d0f491f2e00e82bb018e05a45d647a58b0e0da436781c313b6070451d81370c8216bc2d68b7d0e6b00fc00e87339b9a37243978dc48e1b162c1b686550d7a1db4328470b8b9e1fb235ac6810d6a342a1c5c681037a06fc1c54703864e1ce235ac1bd037e)))) (q (q (ReplayFast.packedGroup 6 0x264c8d2888f0c7e2cac2d68169163d02ee21f843d165616b458f40b981121a0409b85d70b0e0da40e181bf02661cd405d86d1017204ec3df89b9023205ac21f843d158a16b455d416b838606fc4dc8a91003a094c0b580c48233070c0df89b91522007415d81bd14f20da42c386d10b36175c043818b01162afc0c98ac5187a223c74e8118832715e40e1858b038216b4320803f085236ac0b8c4b1073505ae0e181bf13722a4400e825305760da42c386d10b361e3c4c991a5111e18fc56285ad157605a6268812082770da42c380890e6a1b442cd80bb0d1a1a0409b81c3037a06fc0e0813f136a27cc09d8a6f0576094c00e8169150e16b4320803f14f637140b587cf03e105ae0df81c3037a26d421e81c113e613442bc858b1326200406283ad010e0e1c206842914fd05a60de81bf0d02022409f81c3136a04dc2eb8c3d110a448c13786e10e0502e6340808902660da42c387350da2166c09b85d70172203c0b48c15038606f40d981bf0f7e26e453c8ac5157604f42a1874704ae10fc61e84d1003e223c4c9885f018e145c28a8015218505a61b4858701121cd4368859b0d0204dc2eb8c15038606f40d981bf0382050409f89b513e62a1c53d874704ae10fc61e84d1003e223c4538993018e0054003881b0276216428b914a8277022434081bd037e1ea2099c1bd037e387409f8a88817702242c383690e6a1b3205cc0890b0e0da40df80b9158e1cd442a40b981121a042c38369037a06fc09f8a89121a2152044c681026e161c1b481c3037e02e44858ac3137602241298257152e20ac05d86b510aa16bc38686ce817704dc05c80890d0206fc56181c31376095c41580bb04a62a5c1248aab069e06f454281c113f2134c099811f01e60742099c0b9011226541c581bf038626ec1278aa1026e1a045618257105617fc56985230696175c3d1856d02e21c52098c18b032602fe432811e817706fc0e189bb04a62a5c1248aab049e2a840e089f906d2162c1b68019003e02fc05d8acd0b62082c328821f0482373a044c1bd037e02e454281c113f22b0c340813102d6062c0ca834905ea2acc0b486b509a6047409b81bf017204c40b581bd150a070c4dd808915562b0c0ca82f5156605a435a868105ee2a842fe882b04de04ec0c98133064a175c3d087a72246229c13d863f0b3e1f4a0cac1bd037e1a0405c813102d62a1413787410276064c0c58ac3064a07044fc858706d206cc11482d90d6a0654401918f2246469439c811f0d1a1334366867b15c10b6626982bf234d08a609d81bf017206f454281c3137605ac0448aab0d02064c0988ac3064a07044fc81b3003a007c54b8acd04521ad43a282bf1006448c137827b837e1ce434881d183c22ada09dc1bf038602e44dd81bd150a05ac340818b02622b0c09d8325038227e460a81b306c6160436982d90e5209bc3a086df11061ad426982bf231e46940c7811e82d704c409981bf01722b0c34081bd150a04ec19281c113f2070c4dd8c1503660d8c2c0816b0da60b64394826f0e821b7c44186b5057e1d8c3de80c5031f006c3af416b837e02e45618681037a2a1409d81c113f2070c4dd8c1502d6007400d8a970ec21f1c0c782f705ea2a840e88ab303ae38920c7c1c1037e02e44fc8131038626ec0b5801d152e007c56682290d6a0afc3a28ac30d0206f45428c150276006c3b0832503660d4c401918f0f82448c89a827b026e06fc05c8ac3037a2a1419281c113f21a041b481b306b609bc66f854d033e386c078818e84f707040df80b913f22a5c56682290d6a0afc2698879158606f454283250d0230541b185810e52198c35d826f0a9a1cec8ff85a8845307040df85871c66203a0b5c131026606fc05c8ac3037a2a1419281c3137604dc2c38369036603144c9816b04521ad4366819504f632bc5598da305ea0d4a114c1bf038602e44dd8133037a2a140e089f906d20d6c25e80f101e6063e1548ab682d706fc0e180b9137604cc062878b2246264c56181bd150a0c940e089f90d021a340b586b5097a063c39c826e82d704c40df80b9158606f4542832503660654114835305ea05aa114c1bf0d0206f41144195838206fc05c89f9056e05ae0b48ab2826304cc0df80b915861a040de8a8502760c940e189bb071604c42ad852302e209bc0b58351018a1e2c0ca9123099d0d460e081bf13f2070c4dd81cf982a007c722419582e206fc05c8ac307160bec3a181bd150a0c940e089f9026e175c2c3836903661e344c9856d06a61c4415f86630d9a1ad20b5c1bd037e02e454281c313760db41ad808701122aac12180b9037e06f454281c31376022c56d808915561a04137817102662b0c09b85d70c1a18943ca91f7105504c60df80b915860e2c0de8681026205aa0b8c1bd037e1a041c580b902622b0a0b5c1bf01722b0c17d8743026606f45428325038227e434081370bae161c1b481b30e2a22f446388c922462eb415f82b70d6a2acc137854d0e72217c34684cd1c6a1b32099c1bf01722b0c0de8a85064a07044fc81c31376242c34081370bae161c0d9856b0ac610e421f836b105617fc2f885fb07162a94099871511922eb415d82b1057e2a5c55b86b50b5e33da099c681037a06fc098c6d904dd02e634080b902d604cc48e81308267070c0de8681017204cc4e18137037e) (ReplayFast.packedGroup 6 0x9bc2a08113011206f40df8681026e016465780bd026a245c1378541038626fc28d866301721efc26987450bae06cc00e83e70872017442f84f909ea231c6f28e8b0e1e021432c910506dd00760448681017a04d40de81bf026e09bc2a081c3137e146c05c87bf057e134c3a285d71642007409d81bd038626fc0d98b2b087e0ff205dd12b0f4500760de8b1f038626fc26987450b0e162c00c801d15e602ec1e340bd8d0202243df8c15038606f40df89b914f204f405e801f0036030428b90c08183022434081bd037e29e460a81c313721efc05e801b027a1d8400f801d026e016413783310a86198c05c82bf09a61d142eb81b30182031445688af10be2eb421c843f157a2b142ff85fb1549031643c82bf09a61d1460a81b30d7616a48ff85de818306fc0e189b90d0202243df80bd003a2a440de8a79026e09bc19885430172134c3a285d70366095c127824901822b1454e8aa91012217c2fe87f1118e0dbc430818c817b06f40df8681026e0164137808914f2150c0e189b90cc602e43df82bf09a61d142eb81b3017a031456280c70696093c54e85ff0bfa2af4109836e818f06fc0d987bf038626e40de8a790a860314562833102d210e409989691579031612b843f02d102f6340813700b232bc04484ef09da04b4745405981721a0404487bf057e134c3a28137038606cc0df81050a8604d44dc8119158a095c21f8059153a02f40b485190a2e0dbc3008abc817b06fc0448681020a04d402c8a9d038626e409e87bf026e305400d80bd06de180455e83cf0ebd02f60448681020a04d40df87bf038626e400e8a910032016454e8119158a10fc12b854301720afc2698745026e175c1b481b306da1464455856f02de166c5d6820b0602075c556405981121a040828135027a1efc0628517026204dc3408089020a04d40df81c313720464562843f04ae04f405c87bf057e134c2eb8c15037a02f40c5811f0f4e1ef4453826f018e18ec30780590ebd04c60df81c3039e26e205ec1c3037e26e421f8257017903160e181bf01121a04082813513720464562843f04ae150c09e80b90f7e0afc2698745026e175c60a81b302d6177c404856f10be2a443f885bf02de0d4c17e80c50036063455486110ebd031609880c4831b06fc0448681026a070c4dc813d01721efc15f8c15003607843b0869d0fce03cc138829682df02e434080890f7e134c0e181bf020a04d44dc8119158a10fc3a2854303660afc0b58a91065a0ca455481e10d3904660df80890d02041409a854301721efc2698745026e06f40d9816f031a2a4408c856f10be16fc3d588c703e22a740e88abd0bf606540c9836e83e305bc0e181bf13721efc15f84d30bae0da41b685fd06de218455681d70242006400f820b0b622aea0e8c1c3037e26e42c3858b049e017c0638019003e2aec2d883c6832b05bc2eb81bf0bfe17ec552871506dd04660448681020a04d40df81c3137202e43df82bf0e8a04dc0de8439157a17fc54e824f04de0cc408c8132831b04dc3408089026a05bc0e181bf1372150c05c87bf057e134c3a281bd036605ac21c8abd0bf60dbc0c681938dae09ba0c6c135037e070c4dc81b30f7e150c0b7816b08722af42fd836f0bfe2a9400e82530bae04cc38a818d1186469408f416f837e146428b836f0bf62af20b5c01d04a605a6098856f0b7e0312099c1c3037e26e42eb81b30ac610e455e85ff0bf62a941b78bad11921c52082c0b90d0202243df82bf09a604dc0e181bd037e26fc53c851b02662bcc00e8105087210fc5908b2b027717fc30c830300b61242099c1bd038626fc3408137037e04cc713824f0c3217fc5908439020904ce04481bd037e29e428d81c3137e02e434087bf057e134c3a281370bae06cc137854102262c7c05d8119020a10e421f843316422cac59185ff0bf62d0c30c836f15fe0c0c38a832f23b104163408089037a06fc13781190a8229e428d80b90f7e134c3a281370bae161c2bc836903660d8c2c0835b0382217c463825506de1ca42e88cdf0dfe197c08280f1055212dc598411986c6160436987291bc102ee0de81c3137e06cc2cd85b10175044e00f843d07f902ee4558b2a8173022434081370bae161c1b481c3037a06cc0df81c1017204d428d8139137e280c59681130232203c3688855163e166c05d8b2b09a21d1c61e888f0f52217a08cc11301121a0405c8135037a04e4596851b026e175c0df858b06da198c458826f06de15046f083070e2e22f489181190686389c39d85af0c1a194208cc66301721a040448139026a06f459688b106de0c1c28d81370bae1c5c46288a7117a448c0df826f1bc2150408981c3137e161c1b4811906821ce434686cf0b3616bc05d863f1655046633180b90d02022409c8135037a2cb4458836f060e146c09b85d70e2e23240df826f0e82044c0d98bad02320cac34e41198e8206f40d98bad065e078457f411381121a0405c8135037a04e459681c11406070c4df8137037e2bcc00e8113195e22c41378de1174e3732089c681011202e409c81c1037a04d450181c3137e00741298b2d122e04dc2eb858706d206fc36686d101760464063805b00ba186459086010bf216641b786a10d3e196c0b78b310226384208cc1bd038626fc1b485870da202ec2cd81c11406007412982bb0f1e)) (q (ReplayFast.packedGroup 6 0x21141e88384950f01347dd4a858b96102c6264a838b9640e2540c1c50ebd29fe20c839c94fb172c2c84a7b88e64102215c5c9085529de00b8fd68b47168c3a74a7388e6403a537c0c900fd287e00b8fd4872b0e542a149a58092430240ecb85083a09046db8d6f13c220744d249ef802e45ca4f0cb85083a09046db8d6f134a00cc1cc49c389ea2d624dfc14901f209ca3d7c7af029126ee871848507360e741cf8403195926e62f4838b105e0e7c87249a3891e0a546828aee9143211445044a1894226861da839a933b211c40d8994933720644228995a31a0e0a4b9c48f1c3125a616f9020923b0a542b44917876612841cd490d841e354a44ec5c7113923ae02684f50b8e42422f4c04d0bd122761f5889c918b0b1c36843d7891a1d7c2c88825108a1e9c1eb845c917f123446048bb840a35ba458c72d0ded22b62398e1891570e8c3c748a78746201240fc81f0f1d227602684f519f2224e2398ce28c3b20e430e48918ab206b2447c47301ad222600a8f0e910b12342398e0f0f1d220e120877c90fb1eac464487388e634da433c1490f621f9a42cc2931b6d21568c48dda8e630e9439848358d6216aa415c1e90586079240ec2670fa520460fc8d6e80f701ec0e6480f853e07a2403c07701d5201624690c70f1d20061d283a31dbd133e2398279099d1fc623982d88e631cc45eb47d383ca07a4161820a8f9f00e43e5c037073e07ac2a447c5854e079a3e0c47315a9171616f85c506951efe3f488ba8f77211c22d4585891a16123d1c3a508e61e8a3dcc3a5071d1ede239842989ea013421447a98ae215f421047a7891a0e4a3d2c33d03591e8e1c1919f0f1f12341c8478d8ae215ec25a478b85e245342c384b48e970fd41b94747809a3d0a3a2c123198a268408643958f2608140f281e702d60e5239ac4a907351cce0b980e88e23171c8c4435d86ba19ba041c07d1bc6020a387c31104491c36148831301d10b762e582dc816f0eac0f680b68e0f06fc0e1807c8c1f0e8c307470386120a422d1c0170b4513b606b8011074a08b2269c5c71ead133e00b84d3099e13b2376c3a5016d1b7e41383908a27171c1f585128dab0a8c35bc23f03d11ad61ac836703fe343a34fc3b900751a761fb87d08d270ccc178469183d237ec0f2468f840a079a25ec4bd1e9d1a061aa836106be0aa410581e6875b1acc1d640b383da02ca33fcc6507123182338c29d1a72079a329c20103cd18fe62d8b0b01ea287a31ec63d161e03cc514463d81f203dc500463b867a06c2308c4130c8618ba2dec1c1037e039a1cac3950c2216f230cc25d01b516f61ca85bd088a18943274617893a0ecc1cd461383a6306c3e2461184be16f2110c15d0a1d0866110821905e1183e1d28ebe8c03206c2f9c7650fd2177a2f8c2790bbd168e853908710ba074c1c185a30cdd17a627a83e28bcb1f1c3f385df83a607ac8e990708bbb0ec41cc45db8b963d622ecc48b1c3116fe1d984a30735167e24184e101cd16761f583dc8b0b15ac42388c08ad70134003449f893e11dc2324563822e03b22b0c771103a0e422aec1170055156e20187928a870edc1cd451389ea013484b43d187a2116a288d0b507c513be2e383eb05b113b61c2881b102e1d9443885db03a9134e00b81c5215621ac16c88710eca19c42f281d489a317347af43cf879e0f4c21444cf802e17742ec81d5236e21c43e244cb87462042262c4f30b9a42da25ec2791eb512461f381cc88c3123421fc2df09ee2cf2219cf5f0b8a3d5a214d17d08b502ce00880b2881f071c61143fd8b8625ca1d6c1c708c10e2e0268d8886df1d0444e436b8e8e22aa1b2c1c722fd0d4619982a8869f012c383434b838a42921a1c5c30e950ca62e3908482f701440bd4059849e0162192c1c71a750b6600b858484af071484f424b860e2012098c257026102e612580b8857f0b0c32942bb801a369a13dc04315f509be2e9910884ab0adc4f742538e86201a063c67d018d031616880c4849310fc2f442298a4e23aa109c5cf106907c62e7886683a3013456b41cf8cb61aba0cac2d110a9064e19d8d5a831f307c70b418d89c6203a0b7c2d310f905ae26c8aa682d314ec2654141a352122c707413d89d61214234413b80220eac1c14137888e036209ac6410b6d04ce1d18c98826310fc06189a30bd1046628985710a21044e2498390820b0a9c0f440c7862a0b34394857b0da1031626f885481830c3c3768728817b087c0ed40b98c2e1312044cf67080a3dc200ec1bd037e1a0400e826e80b3017c108401d81721a04044801d027206f40e081bf027e27cc15f84d3038626d43a281370bae06cc3708541064e0164545851905f61c5446388c910be2eb421c843f049e29f454385ff0c31016600e83270112150437080b90d0204e40de81c1037e04fc4f982bf038626d43a281370bae161c0d9858b00b2145c53e85fb0c022a1c30c825705ee1a4c5d6859b0b3a235c53d873b0e72184c34783bd14fe0e545414059826e1a04044801d027204fc02c83270a821b8405c81bd038206fc4f982bf09a6070c4da81410e8a30541b481b306b620242b791230f561cec39c868d0d2229dc2e5818f023e03c41544059837e070c0de89b5087210fc53e85fb150d007605c874501121a040e181bd036606fc3df84d3057e02f409a851b137e) (q (ReplayFast.packedGroup 6 0x406432d87191583174437b45a387da3cca15ec003038e01344df82d505be40847248f51057a3f5c2d1901b14fa38246d345a39b42196c2e982411b96203c3be8ac10ded0af64df82df2042196c001901705aa01340e385a3203a0af480d8dcd155a32ac38c87650fd211ac56b85de857b196c2e98241057a1df24dfc4f5009a071c6ad8757137e1d6a554c39f155120b61d581ed10591efe08b846b04ea03b23c5c3b70b75000e3c5801700222c343c58017002a000c246818f040a1a3c14988bf107e447c0818101022e00dc78780c903163d1a3c5c0030ac7071c2c2440184ea158a001c0f108aa000c200801700221efc3db8b2d0f162c62596ced71b9229aa3dfc4010022005c76d818f1fad1e2e1ba848f052a10fc0e38ee918462a8c77144018f161efc2004b199dca2ad4586cdb314d63b323dfc37512f604fa3c5c40106ea000c3c5851322aa17045a947b78f26150c1db82050aaa16ec26c84b68f17000c2f4c1c70f6e411a289cb4d209512460e38b2c880310042478d5a8803000c80f4395a23e20fc22e400381e2000c32d83950a26005c008849106ea43fc55184011c1e3b32248c6bd09ea12441f585c7161a1e2c2f4882f1da211ac43d8b131861144e1ca80030cb613d407885130f7e12441ba90ff1546100477047bf8d7a01340e38e091ab610a43f3848508d61aac86a8b18892312443c58eec8a27071c289478b8d7a115410281e503ce0cfc3b382930546097c5a8913b0e3a1e2a248c7191aaa2d4423582930922079c1028ba6872b000c32d87bf002e00446d3837521fe0e5468c889d1dc134666e38a6b1da92e9e6dd8a6b1da11efe001865b038e1efc1ba90ff085215ac2398ae920752d466aa891b08d609d48fc47bf838e1edc80e40038f7e2df40088b510b36000c6c68fe480071efc0018b7d86ea071c5a68ba716fa41225a8c375038e005c5a88b7d8fda170468c4b51802e2d3455a904891cf0edc1c547bf8f7e239c0088de5000713d42e6800291cf13d40268ba711ce19545be846b1632385c1478ff08f7f13d402680171c22239c69c8b7d08d6408416f87be91cf071c83182df16a23bc410288e703cd385e16f85cd0f7d384600b8ba69c1f1af48ce81fb18620cfc1d78b3a88031e4c1db8400892317442484e0584ea177a248c6bd0cb61c6448d827509220a4c3544491802e41c46a187e7041a206424886089bf717042cc4d0b8f260edc1028d0a8f7f195458c8d5504ea1c0413887bf0dcd37967f8818f1de5246e32a891a9bc71c6488b4de18c8216d26edc48b0469373e0fc80bc986f1c6430241418746050211ac01704692f9e32b8c3687ab12341ea83d907b62f9a1eac1c713ba0f541b243d18b220f443af40038006000485b837d211d37364e190189b8b0a3c8d84dab874646844554da79c923f5c12c8eda9b1b2c8c6e68d8c9b4707740ef81f7045d3686151823d03d136660238f189b2706d40dc80fa8c9f16ec134864e9b1b29ac5918ef89b13172c7bd4d5b809a13d41b242138482084a6aac6550d7a1a0a69cc5cd204134de81085c92035347624684f3080a432260ec4f5009a42dc60e908e906f101441b46e58e5e1b9268cc56b1a0d34562e585cd20b1343e10f90d29a1b13d46704c238b96308a685c1e511ba00ea684c26701b52c4632a8b109a0f13d4423883923323382682c41d170a09044f0839909ae18441e34cf98b963e4a67ac5cb201933ae2e68f9899bf19042dc4cdd8b96409a656c5cd0c6932ae27a85cb216d04fe2478295038e1d6c1b2879d2132040c09f91c898d31c8c3454b4d809a17345a64b258b922c9240ec81d0c82035261ec5cb0c692ad600b8473156a267261cc7190de930de38c8688960f3b9c7ae8011160d30d600a80111d5d308e27a89cc8c6b16444228634983b0df43af4c1b8a16007231ac8c109ea013431a4c158b9a40b25d3c47316fb071c2144b598b9a41225abc5cd207d17a627a90b50bd12d5616f903e96a701345a64b51838e43143ad8365137f1eb484c89be969b13d45a6474780961d1a5a6c1c7000e0d9441c8d92969309d441a8686932b11cc4ca4b3f8be6211a31ac4850c6a0e7259bc473216d08b6239822d11252cd640c813a95d3171c40d883915d12cc6024818b164e1d6a597d0450cae4102596c4f705be1ebe024818b0f5e1d6a595c7650bbd100635e84010b7609a485d4b298f56235a593c79d02052c96855889f0ad1268e23989a2959b0a4c5664b23983e0962590c65516312c7e16f827296331af43434b13851e434c0ee820d0bda1c04344868b0caa16cc8e14b118d7a1a9a586c3eb0bd12c1e192899c95ff13e41f14afb875e193a2f5c33f055109662f58c3903f20dfc0f381dd04b20ce446c82f095d30fac0268ae894d746740fd81dd14d6076a57ac44910d92bce46c802095db012c7a940d5883a0352574cd0707012b9616f8fe495af09d434449b98b8e0fac4dc4ad5853a194a566c2d504e52b2600a8f10958f03441784ac580220eac86048e78526239a560c71f05e12a0600b8a809577071455d474b87e61d2a55dca9114f92ade0bf82f0956b1d943f485f0955b172c4354aab87d6171c5484aa987ce3262553c41b082a0dca552c5c707d627be0e289ee952320648498d071931168e2398017038a09e42d1486790ce09ca1e8c0011032) (ReplayFast.packedGroup 6 0x38fc83887e70f02026447989ad001603fc0208dd500260fb40314099852601a4018846b01da38fc13a90710fce20641478e23058206cc19d80170c2607ac01e8037073e03941c083ed1ba900c60a28e23028600c47268069008a38040d9812302ae03b4073853508fe0a7415080991b1a0bc40fe803d006e0e7c228823506e612140d2810e813306cc0228e01053a0a4c71f80311c9a03ec73581451c46048c0ab80e70542038c03480ed02a61f9c13982d508fe14d40a18dd5063605d470982df1ce2071408580990916391c1cd839d0762268a04cc1b9142e23d422c820f0016210472d87ad013232ba0e2c1b9036a043c4ff8485041e01ec72d83e7222d054e71180311c9a03ec73581431baa004c0a941938736391a0abc2931c7e00c472680fb1cd6051471181431baa004c13a90710fce054e40c884508b212142458e4707360e7c1c141459cfe01a20a1c069008a38040dc81b7036606ec14e82a10246039401b89ab03fa2ada07fc1b9036e06d44798a8913e503ee02282a71c01039606880e5051a0bc2071c31705e2098407140e593162b1a034c0451c0200c47268293053a0a9c1508e6b1c7e399c0dc81b70366048c0728069090a122c0878e4721e6150c1cd839d0886395462783b50ab2028c3598373035e05dc4fd406980d21162072c1b308d603b4074831305220bc40fc837f01c7098c01b4069836620fc42384090fd22bbc8388e5504f229ac7114045806239341498045008201a40718e0b1b25038e00a8dd500a201ae70980031c7d01a60e28b231c4501160188e4d03720a4c8798e471646370c2468e23002e1e740e28e0d1046012c85088ab1bce398445d8e54806306e40da829306ee38fc022806b006238040348e2304f2399c32c847d025a03bc232848501fe1e6c3d6800b013313ac0db81b50082054c0a28e1280d301146ce403180d6011471f806506ee048c07680e708f611f473382791c46002c04c80e30676457c0c3907f00d201bc0d780370062081c8a640e381ce03b40dc81bb036a26b4087806902d6363418d8a0a813305cc8e2814b1baa379c0878015090a12a41a78e4680d70a4c71f804506ee06e40dd81b501f6380409180e7140226bc005809900d2052c02a404584ea38fc1bb81b9036e06d4149804501c6050c07289f301f63804005810b02ae05648e589f713f239c403586dd13f9050e1498e3f008a038c8f180e91ce20c4c07491e302e605dc1bb81b9036a002c8b7814b1866280c504812d0dba1ca450640fb837206d407d40e384ea06e40da812301f63802022c2751c7e0ddc0db81b50526384c0a180e301be064c2758467008a0512233c7ad0fc641c20c9ce131c7e06dc0da846708c6197c0c982ef1ce20b7c53c41439c7e384c13a8377037206dc0da8293151627cc022819320e21f9c3d88143028a0b7c27591031ce12a2e71f837701ca0c4c87a8c230a5e360c54581930aa64562545c1b9037606d45454c239c2606e40da846708c6197c0c9911b1ce12a2e4d68a8980d2002a53ac12301cd282e0db81b51416038453a8a8b0cce2a22505c1b9036a282c5004045808a01246ea907f1bcd18fe23c8c22858b0b1431f469385821a4a6d3c2391b811e6611f8e1e827f1ddc40c802b027e0e0a07dd0710f3203ea6c6c0e701da14d40c3463f89b63a0a31ec63d0c7d07fe11d81ff03c535a66b48fb109e63eba6b4c4f91ff5335e66b855923ce07a259dc4450c4a2cea6aac5ff23650e561ca8102912302a444880ac995b0bd46564d1988a61942682c53b030d1dbe3b788d6995b0ad440147dd8fba235a655c123021d30f613580d8984719642334ba78672097c1784b7d89c61b225a9c4190c51132e00b81c509952d362e986f4966314a426a854f06e52c4e1498d68960f37743434a85808e0fb41f1444f889e180a541c2c1058e1a1253bc2eb066e057a4dcc4730469268e2ac83728e231c44667493782ba154c0b1490d851e07722b1c1730105144e0258a8488630714486436f8a8e0dba1b5c1bb06d5092e3a1824a8803171c54140b9886202e212cc5c723ad0406080840120e1071e0b980e6827f045c49b4003827e144c0e3813f000609640088563117e210441988eb1dbe373c8174563802a3c720e3c13f038e144e1d184f51009071e00181c704b3158c09f41c7802e3f6a09fc513027e004400089b91662071c770889d11d60fac2e38ee5105e0e2c4dd887b08d62c4a0e3c9b90a26000c09f8011002a0dd40058a7704b2071c61e8b311dc6372c6d985e9017a21d40fb828f05123b941788473134608fc57c8b0696632c8c4dc42599cae096476f4a77825e071c02a8c3d16a23c824dcc513027e005c00181c71fb6270c6568fdd1fca2c347f089a316323f8a2f4c37520fd144e09f80111db6144c2f481f9017a071c6e645e9857a04fa289ca77027d0af600a8f18827f0af402689b916fa144c2f48b0d027e40f22f4c13f0bd1144e5be8b4d0006071c2898b53091e0a545a88b311ebd2df64dc8375038e2df458c8c3d04de40e25a9c1c7187a41125a8c0d51ade3414596c26907c12c3632b8b0c9633196c586c37521fd2b5e2b9850a937f0c2c17442bd80060af44df82d505be405c0e3901f2042268c6e6901d0923174438c86570ded0af615e83250922211c41c89bf112623ac16a9021203a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d448a41c38b9624aa0e0c407230906ce11087a680e710140e8401b803601cc2c0858b07f20da41fb8a01036506fe2e185908037070400b80150022006c6e98c1f1b49006e0e181bf0035070625d83ed008e06fc0e087e50bf112ee0e181bf0036375a211c4f90f5d1086246817a878b123c0bd436d8b9a34ba1b4c0090e0d018e031877f0ead0d9632d86aa86c709e4309435b87d623ca176c0470b8e3302113c7710e9d08968598898844341e43fc41bd802e074a0d9c1c3037e1c1c039807e82f701b422e40858ec2381a00dc01b010904c64fd81d2811711cc376406d800e211a00ec0070dbd006e036801b044a022c176813100da006c00e865d0366002a098c579037a06fc2c0800906ee14240af408b84de0ddc2a4406d86da0d6c2bc858b00da10840988243044a307c2c3919d078a1944110808b1bf229e43a841318036070c0de836306da02ac2f08053009e0bb42fb822680db006c1b1836d06b60dd41b2806d02620ba2036c06d06d2006c1b2837506c616041b6876d044e471c17685d31a6222c2036c5790b16006c1b484a7073a109c1b2806d02f60bb21b4c01b0a1e0dd41b2801d21fe0d8c1b6873e86cb197432d801c82630bac87f873e80db15e42c591c500da06cc213401b803604c417691c506c904c61b2865f06ee006c1b1836d0262013c505413186ca197c00d817b02610d9600d850f00a643cc098417b86c60db41ba907f1415024e41987568037024c00d89fd0015006e04990f306b60da415485870af2162c21184bb1c92380c4908225183e006c6dc8def1cf6101c24980110fe5006e49082251cda307c0e181bd03820a5424988a50d3628c44e98b030ea6006c6d44093812616f41124093837a07040bd8093021905ee53e8e028127089404987e11c820a4c0f091ae81271e1c0bd822b1c8229f44908225183e08340de81c11c9237a47018db31092043c5048e4f090a375c05a800d0f02024c1e48364836700240d9417b94fa380c0de81c1021a043c1498e6d090a08ac4908225183e1a6c4188de9080e22cc4108789012636cc05a8dd7043e01440bd8e5d1c2a13ac2e38ce08d37307c83c84090d361ac44598da907220e7c1d38c311be516f62de81e494fb08941b4835b01e20aa42de81e6836706cc2cc46e395de227c44c41b3801215e41b1858106da1db42e9822703661b8a4ffc38f000e209a176c57906c616041ad82ec803b15e41b1858106b60bac284801c8a1f15e41b1858106b627fa036c1bd037e0d8c1ad806c85db0bb4287801c941743fc1134a098af216040288a08844b01cc1b68363044608940e181bf00fe0024500c05114021744505859894f310142058df0941728042bc85810cbe2826285817a9407101c1c74a018af2160428786e293ff0ba460d49fd8b0e15e40de81c106ea0ddc086810f054e12ca4fdc7610f8d01960328b448e23019438845d980ca176216ec06505b922b603288ac87a301941e849f780ca2c9231ac0650c69131603284c493e7019460e49dd80ca2b124e1c065138525ce032897293ab019455649cf80ca2cda4e6c0651399144e03285129383019453e49a580ca26921ebc06507ad21560328854935f019484049a380ca2b2a4c1c0651a75207e032881e88530194214456b80ca15aa2c2c0650b0926060328d9683e701940f943cf80ca0f3a3afc0650ebd0d3e032834e92d7019485b496380ca26021fec06507f924ae0328c4c90df0194437434380ca0d0a48cc0651c3110ae032842a922b019484748f580ca258a3acc0650eb123ce032917291c701944c1432980ca0ca246ec0651c191d4e03287528e9f01943a7475780ca1d5a3adc0650eb521ae032886a91330194855486980ca2752420c06510d1164603285908ff301945c0476180ca1d82003c065000d1fce03289dc8fc7019470447af80ca1eba3e7c3a50de11e6e32d8b4c8f0301946a9408b838606f404546f180ca43022dec1d70b791b8e00e85870af206f41b1858b06b61e6a2fcc065218515262c381bf0b0207042de80e9051e120a110c8e31b7e0e9473e408b9602022c4e7808f1381022e0e181bd0dc501ce10683e70b1616041fb83f90bae087c2fc85ff00e6022c71241318af2070c0de858b015202ac1208420811743cc02b81c3037a08843c0854901160904054408b8c1a162c2c383bf0af2070c0de8423122a2464472896b12ca022c09845498af2162c1b6835b084224ac12181e503d624542a442218b3215e40de81bf06c616041ad817b0de2197c17582208de315e40de81bf0b02142c28486f102b905ee2c38579037a0d8c2c5835b003a05ec174479b82f60bb23c0c1c303821f3a389c7f90d711b762aa84b68d77137c6ee46398ffa1fca233c25b03d20cf4178403f91ba00fa229c4e32271104668b823284b7079c12d81e887f707f411c81e480b7016c421426184ce037211ac1d70d11081e328870b2291071626a853306e506ce028850e83570cec08881aa830f0ab4136827e82af151c36c873911961c4a0a9c44107f20fec29b8604828b051482f84f91f99051627a84f31f9d050e1c4841081ff097412140fb835e15c40c340e5862e088a071c44d07f101d603a86388133226435d40698a761cb2022c453187900c60228e01024601a4018846b037206dc0dd81b5052603b413a828f1c46) (ReplayFast.packedGroup 6 0x4de0dc81b703760ec401983731356060429c8dd507da26c207dc0310246043425684a3037206dc0dd8137076200cc1b989ab030606040bb8c1b01f504de091803904ce0e643c38cd5026d064e29a848280d7064c00a8dd508ee391c1ba915100d511de0c980111b62169c71181b9036a123407e879d223e208c41f88ab111e39546e28e66832711dc6d887971c8e0dd40c987af92f61d4a2d3c7af0b4e36c23d7c0170f2e1ebc7234797837206ec0da848d074a03f401387710f2d1ebe00b87af0ea6207e02090f28f5f005c0c9c1b9037606d43b9911f004e03f41cf83a5090a064a3bcc1b703760104025804d008e379c7098dd5019205cc03e88db12a201fa2d3c01708ef00c43478e551c7e000c7098477008243cc72384a787aa0f5a23bc4a706ea11da253c1b7037645446ea806387da018a23bce470746207a142c1b90376004401387790f7101be00880150b4e354c03787af1d5e014476e8ed91d9213d400185131dc63b1c6e5879912dd01be6a986db00223b7c2d38d530db60024008801500021ebc0378ee70cba129c76d83a310de2d34770876d1dc501be00a85a700221ebc03781eb050a1acc23b8edb0746101c59c85aa88ef169c61a805100223b246a98ed9002a1ebc14286db08ee12142548ec7052a062c57781030f3e228a47ac2a31aad01be61a8d53002202f403788b18b8e3b82037cc351aa6169c0088ed903ce07941498339081e09d40ec806f21ee08ba142c28500223b92142cc351aa60a3c37682850b4e434c03790eb043e083436d80110f323b8476f8ee307d623d223bc051130a15ec2b984771119129e32e84a7073622c44c24d6d9b42096c17845a78b4e354e00880171d99350611e8e1e92df43c44b74d3b94f20cf40ae4c29847e1df2490c3a3124125be376888585120bc22d3c011002a3abc00885a721e63b6a2d3c0110b4e467476f83a3110a3b94869828f121a0a14376821f03d63b6477083431dc61e6476390eb02e63b240018edd08fa19645838c28910b00442d3919d1dbe0e8c1c383c112de3b1c44290d11db925be3318edf020a43c477386cb00161acc4b745a78022169c69d486f87d621ba2d3c21f1dc21b6c76f800b06ea43c476d85c707d608bc1d185a7047a3ae269dc00b002230bc76f837521e2077c0ed8edb051207d41d182f1169a08fc77143c38786036c22686069a5f013c8774d178cbe0ddc870489da03240547da889d203933f62c1912899c3154c8f3417985e2162c0bc4cc1894e32be234846588ca0e7422185510a5210ec1b9480b856203dc08e46938372202a263c3090d25125e2a284c7037210bc1c48809109e125a627c55108820dca626c4e30d992bee2dd8afb0b6d04063ce90990201186603684588143028430c4a8d8d662a343fc4c3d8816172c1f691849877173427c8914984723340ef4c1f8c46261260ec0a913f602c260dce1f05420cf40864ba782462e025cfcd9b233e2f5a5c0c03d006e11441de470d8e1a03b2556c15f155a058a1aec35d0709052e09180e901da05d40a58291058204325abc5c707d621525a6c405210627025a2c4050651268625189a09683100c5a0486f880e21ba59bc47d23c52cc6843909304b1247658b84931046227c48e41f387de07ca17cc26905860bc20cfc5410e8206dc17c819e964b09a40ca85af040d2c0e2e9862a828710bc0a147dd8e820bd40cfc6e1224902e686e87dd046d023e05c808f065a067a39cc7390ede0a62580c551084d215e2e7872110ad178619985e095e70c3c178459f86ee167c0774567860e159a568c54b159710bc42f45ad8b5a313a44ac05d11292b1e2a08e8e958b154c0d7451b8a362b14568851515a52b1628b851d15c1146e29085250a36351a55cc4570a7e38b255bc2d309ce43a2556c33703612a9e22483728b0311342c04081809e020418b807e828715140a14a8b871203dc24d4a899fae40641078f1894fb146438b4a7986120cd41784a6b89e62452505c1e503ce07740ed833900352826233810c940344cc30b8373094a29fa4fec221235127ee22382608ebb004400a8eac8dd31ba444c419f8eba067a4e9cf9b1f0e09e47d5496187463baa181c2f906060bfc5dd48438396210a4afcb9f0a3a2e52490c221071d22c626e84648827104c1b9486189d6058a0d5c1ab035d199e00b9174857309e481d4121856e048204cc2b910c2199c04c48578c82180a313c53f08ae130431388569017131c40548a589be03aa3aac3770cba0a9c25581150eaa11a2424c1a1021d20c60af830d05d51fce0fe820105e11f9632d8df48f5f3ae40278eae8f4f0ddc32f90fe89e30dd4278820915721e8e1db803a85930d7c1648d8c8f0f156404f81af23ce45023c0c4f312551d462e38b568e97039c074827508d635b23a4c04b080e0db239fc9610b31006e00d8af2838b006c0e2470780362e9a379c01b16611a4e00d869288cf006c23346ed8036368a36fc01b0e951b6e00d8a6a8d37006c553421980360862117c01b045d0dc600d83708bc3006c61d4021803600822e1c01b0e91140e00d85028b7b006c379458b80361b6a2c4c01b0b110dce00d837285e3006c178451192be11cc288458780221e8a191c5cd09e60c8a2c0c0791a8115e66bc8d7b0db233f22a4c05303523612287c3850977421c43443698b96)) (q (ReplayFast.packedGroup 6 0x30602d80230e3209bc32540b980b6008c137865080b7008c063805b0caa05bc05c835f0636229436840b982de031c39485330a7603aa046cb2900bf0cac39e405b80b6017c030c5ef0b31017e8a483610e4d016e06380230d1a198c35f867b040e2c942cc8359048a0d84132825f04d617bc2b081d90c9605a448f860d0c4205443a0805f00b62ec45df8a9f16ba2fcc19781b705fe0ad48b0405b8a361a3402d82eb00c202e202dc51b15a631f45cb805b13c5018604680608173318c5bc8abd00b6275a046c741064e1b8486f88cf22461ff40468a9304fa2aba030cb91159e31dc67382b5064e067a02fc51b03b21a3417580b900c20f2406089d918ca2afc02f8b7a81830f242a08741064e1b8486e88cf22461ff4046819104fa2ac2046c2f702720b8a030c08d00c20c9c1978c2c80c31d0486f88cf00c24364561819b13b502364f38adb190a2e6c02fc05f0181018646987bd224610b4046827d152e27140308b66811b10b455989d1184e0186030808d018509f60e58e23195902e63a0868d01722a845f18bc716c6300c0db83270a9647f465640b98d1a150413e86a30532271c5ee8bcd175e023419580b88533150419390dd11a21fd41e48bc116be2f4c15a826d053109f62a0874105560c9c370827d21ba233c42984fb0792300422b8bfe85572f844e38a9d17be130421c8303112909f62a086e102722a6c54789b7037618b20c8ca9707922a520a8c51b02a22e6456c82ab190105460c8827d06de05441e48aeb01822ea21b7cc9d07923222155c9e517fa016e15a81cb00b509f660c83c9180d054656e8b9d01830ad4421402380461b3c365857b0ce616642f791490c960d842e985a680471c04358836706be0aac16982cd05a20b1c8a486510bde17ec2fe860d0b3207643398b7d0d9215ec25f84d909be1ca406086d30cbe1bac2d5802302a209f463a8c8106f2324213ec36f04fa32e465e837919910dbe5cc8ba306f22e3a13ec24d039609f46808ce506f233ca13ec26d1c5609f20a8c1b9146e28b45098a3f039609b471440238bea0544011836f08b21a546c78ea288b306e45078a2f1466072c22b8e2e86df0bf42a38459049a0dbc3168ca506f2329a316c741064e1c2465644598e82116439d88d511ae2eb4123862d0cd6145c28e8ba08cd72e5c28a8b928c5b1d0442f8ad1086a2e445a18b6488b30c9c1958b6e8047151c3a0862d0e76235422c802316da2dac28b843510bd11660dc8a2506f2289a011c24d0a8e18b439d88d70e822eb417b8a2100461162316c3270656314a22cc5470e821cec46888d7234a2eb408f82f701ee314a0a8c74108b209340a88c9318f628a463385410a2e10d40dc832705ee203222cc74116e62e544af8a11174a0cac21a81b9158d054617e824d039605446548ccb14620c9c2a081b90fb905463a0832b02a2340c6748a390a82145c21a81b9101905461368fed1fd211cc22c81510cd517d63a085f5196631bc5218cdb171606e412681cb04f917d63a085470bea31546308b6914460cac17b824d037244922fac62d16ee2dc45c485f5171918b617e824d03961dd43168cb10dba29023baccb5148a1b760dc836e8c5b151c22b8ff91c5e1a5465183270fb916ae2d58bfd17e20de460745ab8b562f3c5f48bbd17d62f642fa8bec8b571d042d58a1718122d845fb8c11178a06e4011851d086a150443281208b571d042a3862d086a0de42d5462d97ea2fe45e88bdb177e17d622b869504da414a2d5cbd5142a302c19586950372145c8b545a78e521cac339876c8ac314dc2fa872a896b15d42c184b48a73011c48a44778cae174461c42858cba330209bc8251381029e184911904b62364178409187361b741cc40638ab2029c31d40278372018c0488db1000206ec1d280270eee16441ec828481231de4031c02d1c9a0ddc0dd81b500c6375409b8db1006241fc6f3840701221e24410868f0c5a3952209c37720fd04de0dc81bb002204da1c6c3a50022263c1c683e5090a13ac1c1846b08c504de1d281368307048c0864063802a06dc0dd8062826f089c013410b86ee25ea050c5cd0f01025e41a86aa812b1064209406b8a620dca016c0971b6200440358e01037206ec08581371c8e0dd41cd839d073e100c23b8e67012a00b43ba8789106602846f38b851cc2172c68691791c2502860dd81b512f6024204ac4031b6206e40dd81b503d6079c0f2890d053a0a8411580a11c4607b472a85bf0306379c01387850129060e0db81bb036a029c11c869b136a060c1784477802206e40dd847308ed04de0358e010216025c6d88011037206ec1d281370916009c73587730eee0a9c3e2881310f207ac29c8c6d1ccd14e632a86ab0d621af42d58e5488ef2534013418183f62432085c06b1c02025c24281371c8e0dd46d8801102161dcc3d7410b837206ec0da8025004e07ac1cf81e703ca0e64162810b135a028622380a0826f025c6d88011037206ec1d28561004d025e0358e010062025c23584731cce03ee09180ed051a0a1c504409780d638040188cc50246121404b8e4708b220fc41e9079210e03ec71181371b3e00f209bc2091d26395207dc06b1c0200c46628485012e391c0e691830796246204bc03100d63804662806b1c0200c40f380310246043425684a306ea03ec09b80970071) (q (ReplayFast.packedGroup 6 0x6e415b8741082103662eb851f0e2e22f489187d901b2309c64e8bc7065e091c11b808719f903660468a1d14d20cbc2a3873b0db228ec177857f025e055c4fc40c784d219448a48be70d120e6c32c86630c1a175c06c81e1031a06540cd81871816296c6bc8c8d1af631040dc8743056e151c1978247175a031c46485790ace15fc570419b8336303417e8c8e83370c141808bc2830f066c0dc81868337297c0cd8a5c830f09a48a486630bae07646078d7f1922311c3a18a7d056e091c4648bad065a061c5a541d98a7e09a4328860d0e82066c6068c8f188a0adc197824706a61f7474e8cff06660aa40788254833714fc13491490cc6194430685d70dae29f445e91230f2a1cec1978187160906566ba8c09191635dc52c8c3f1ae60c140dc82b7065e091c2a086d7018d06362b9857b0a11061e13491490ca2094433c8cfc81b309a432891490b9e18246db81df01b2082a08fc1110361036601c880701b1031607a80f7162902fe16880c480eb00c4134865122920b4405f8075097e03160ca870b0d9d02fe16885ad0e16063203ac269229200c4328802300ea02fc33a876c817f1a2432a80b901d9023615b81970602047c46180192216082c0e4828080eb09a48a485ff0062194430685d705a2008c0b786cb0da20314346857b0ae613643b6865b0cba1a842848187003203ac18b82f1063e01d404685150a3e14746a8408d811a02fc0cd81d9032e22f44619123234a1cdc86e81210dae151c53041d983b20de451141d9837206dc2af843521ba31bc62a8c7111a2115c07b8498836f1d040a6916b0a82324a0cdc13921ba23448d2819b037204840cf843518e5066e1bc8a46827315042a38d80817f02fc1bc8d3c817f1d0c05f8a2d193a325c63a8c5f037210d407b8ab8817f065c46191a502420de4524408d811a3204527811f1abd023605f8c7f1a9a293465d808d024102fe05f8c7d1496047e090887d032d02fe2a086d721ba233c468856d234a1c540cb834918f6289462b80f7023d01d618b82f1063e18342eb80751a8e352c6a48c790a32150436b90dd0602232c38a4075862e0bc418f80190c1a175c0cd80bf027210b421a80750bce348a05fc0bf1aea35cc6bb8a590e8615040dc916a817f06dc6bd8d7f14be3324648853f0e8606e415680f7017d06de2a3814d21ba06e41a688cf14b629742b686d70e29066e28b85231af106460da81b91409061e10586b706e1055e3348252829b151c0cf4139886a10e44ef40318046165c01886890555017617286f68063031424082d104d219440a6914909be0dd488786cf03220314331802306e6039c018802f04c221d410540318a7a17fc1bb85970b9e18342eb826905a2066c0c382f3043a0c2c10586f705320464018897f120625e44ab813904a500c61bb81190d1a10d402e86a303c200c40ab8347036e145c0ec885f118e1c5c49d832f135106de4ad83271331017621a8377023206dc3a1852300ba1c5c1a283411186231c42f910b03b2251413e827e83b30ddc1ba83a1028906de4d4894f128e25744cb832b055a09b43708738830f09a4178823f036d0176291818711c223fc02e824a830f0bec38b88bd1186448c88590dd1292061c4a941b78b2e09442aa82a30d5d055e0db88fb12162444484891311fe0c0428b8156836f10d429281b700ba092c4c889a90986067a0dbc8ef11c223a4478830702ad066e2cb873f1202030402e88e483230c5c36a82f0829b165c1ba8269229219442e782d10046077c304820b0322066c3448531221e05341fc80e100ee00e20cdc2d103be082c2cb816f0d961b440c6803911ea15ec07182f100ee0c720c8c2d103be082c88c82f1061a03bc0a6c0090a620fe4073802f00f90306480824b12e1008e06086bb03360c3c01180c106ee0dd41de81d9048a081c0db8191007603b405c8ab7095e03bc177814d022a0a94175419183360c3c0db81910d9e0d5c175419184d63464103857103360c3c0db87290e56008c2cb86c103220ccc19a86af0aaa09420dbc1d905a61c640db42d380460ddc169420780460dcc29d8377048a030407741b79ad607920cdc02303360ddc0db8245040d0b4e12280c1055705bc07642458cf614cc241419b8a6e066a103c1b703b237b43688245036e452439083730e321c8c32880230182081c0ec82b50556077c1bb80090b2a06441698707067618c42a881651ad225e41bc898885a706dc0f381d985a209a40ca86cf0322194411f81d903d10ad613285fd22910aae15582b5039625041bc893e856b24c41bc892e8557249c1bc89248533002449b427d928a256c136894a840f06dc103827d032a079a13ec20703ce0b4413481910d6e1942103c02306ea06dc1de80c1127a255417a82c723e21b444ba832703b2081c122c25f03c9081e01180c1127a076449182b50d46259c4ba85470cc61a348a486510bfa183449690dd0396459446741d9858e09a41518190836f1aec060c023062a0b3433e80c10da215ec8a185fd036e076c14841b78b2e09a447a82f0833f1d048b5419b8bf60fda0c8d1490e460bc20b4c7410a9615ba090c4cd024105463a0832f231d031e3a0912481830b3433e86ca8173139c16986ce80c33f642398fe080b709e4434885d0cd9008e011805b0cb602e41b0836701821b442bd80610e59) (ReplayFast.packedGroup 6 0x10144ff4087808e0fb4471407782e644f203ac0ab0f4a02b202fc3770cba1db2018c77b210e019c1c281671531008e10783ef0575007e01182d104d2452432885d70c1a00c403a80bf0af615cc25f84d909be139c27180bb0d961a3400f80870a8e0e6c03b809f1686078411f82411aae073c32e8111036202340c880c5145e29445208a0500be0e2407c88d110a2126a062c0f7018a32fc58a8cb1066210bc1c4814d1f3a1c147cf408d85e20bcc04680c7003244b2046c08d0cd205440ab40c78a3e04440d882f30a8e031c86e88cf11a215b486c91a510a21c5436c863d093619fc18682ef023627d4097816c818f0cc4195811f161501de05f84bf09ce138c16886cb0d1a007c043857300ee151c3068b4303c208fc12080c70656017c07b88d114561fd4156829b01e203e40d88a0c818f28d462e8cc3196e067415b8389023a126c42787a0810f0b44365801f0d1a02fc27184e7097e15cc30680c714da34f403b8b431ae215141c480d90f4220ec42781431516126c0438cd901e203d419c81b116b50366405888a818f0b44365801f017e138c27384df09b212fc2eb8743018e297c5248a2d0a3e19a40cb88c7013e2d0c1cb8a570a8a0e242178e8510bd031e16886cb003e02fc26f80c7033601dc05f84e309be34ac34684bf0ae615ec2eb8b431ac603646bd876d04de197428440d9885e0e242a281b90e86146434988090ada213c38a84f30929031e0dc874305a21b2c34680bf09c612fc2b9857b0bae09a428f808d179631d4182809f168632242a28389085e1a4c404856d109e1c5424a86d308aa115c2848c9c813f0b443658077830e07a200fc0bf09ce137c26c85d704d20b4400f8d771b0e325c0468a64803f1a3405f84e309ce137c26c84bf0ae615ec30685d701b201dc6ba8c951a5a007c195832f018d007e60981b90e82183413480f3169e007c04f8c491b0204e45a1851502d23592079c2b705fa06e43a0854d21ba234446b91a5175a047412380f3018f31240f08ccc813f0adc0dc87410c1a09a400f8c4916860cf46b2854b085e437c0cf88d10a424694571811d029e03c40d6401f856e304c17e81b90b9e08ac123825106a63a740908019003e27b404f83c280ef175c30680bf0af615cc25f84d909be139c27180d903721d04346826902b601dc11581b5033630246458195048e0adc401912321ba1cdc2a686d30db22d1c0638cfa836b09a405f84d909be056c0dc868d097e15cc2bd860d0bae0b4428f808d178a0c1412381b50abe15340db8b0f03761c54465873683771b4c36c80c718cd06d605f84d903721d04346860d21ba235c5d682b118b6061e350876c80ef06e43a0860d0bae09a416880770a3e02346378c251686320c2a58169885e45aa03bc1b90e8218340cd8c09191634a461f82b7168635842a5842f21be067c46b85230a4e2eb46a28adf049e27ac03b82410089056e2eb82d106560cbc0ad808d198e078461f415b98b60784612408d8cd2023206cc74114b228a45218a63032e147c45e88c7224603641a2832f15a2286c5a18a5281b31a3486e87370a9a150436986d9140e298451c80c795e2056c538850c817709a48a48651006202fc27184e709be136425f857300ea173c30685d705a2008c33186bf0d122f9c32c80c7017603640b48a291486298c0cb851f117a231c89181b51686063450d818714c106d63a0863114a6090456881b50376281c4d991ef23cd05a613485d70cc603642e784bf0ae615ec30681d91826325469682fd040e18c46b281e1047e333417881690a2a14846c08ae302ea14320b4c32b085e152c15b81b90e822b440b4916b0fde1eac13f82950239081e15b82fd03721d0425f8b43031a31246c08139065e091c28a8353101a3a741d4812083b306e43a084bf04d2147c0468bc518de0c1410388bd118e448c5688c83168606346128c93030f0cbc2a086d70e7503666c38c97011a299205dc02305a200c403a82692292194405f84d909be139c27186bf018e15cc5f386890736196433184bf0af618342eb80d91686078411f824105e20bcc05d815703b2061c2848d90830f06e43a1851f040e02340c388c71912151456541d985e20bcc07b81d9046e142466842378e8206e428f8207011a231c5688c5883b332dc0468c5481ef1a5419582b101ee017c3b7829a82af055c0ec88bd040e142453342078a3e1c5a0ecd12300be142451941578a1229a202fc69500bd02ee17882f30a2a115c0a881570e8202ec5238a3514aa1a541c4905c8177067405d8c73092e321a0cec0f101ea03dc0d88b1a82af33646508a6d01ee02ea0a8c4570a2a067206cc4bf0ae618342eb825103d2063406c851508ae055c0a8819d8f6a29f20c3cc75011a29220a8c45702a232840c3857f01d5061e0ce8c6a82a3055c22b8515030e081c1548333067607640dc82b7017611d407a884b16b62c24123815083b30764536420788ae145407880bb14da03ac2bf81d9947a0676370902c81770adc23a80bb0239061e22b8515143230845f781b9056e1d043138475087a21344e587ab033a047457e80f10676027c0d8415785e60bc41998157030e0bf417a8be4830f055c5e482f718d5055e182830105f62eea06cc0d902ae0c141808bc682af305c17e8c9a81b303646258a671b22305c64d832f048e)))) (q (q (ReplayFast.packedGroup 6 0x17347e1453f87da14e48ea82d88a7b11cc29dc017079d139e23983ce87b7139c1cd43cf87a20f3c2fc83db180914de2e38fba8a67171c1f587f08a4f0504292c46b0041044608881eb0ab9148e06286a88a4321ac4348b750eca216c2358b490379147e4358b750eca11ac0de82751641147610283b719bd13c6902820d05c110ae0f281e704560a4c2158d8b13ed114e2c888250413122c6cd409b99be114c09a404584121e4c27891910f46026c022451b86be43aa28cc53707f1143e1f8850e8a2f0e9419e45158cba143615386ae89fb0e940cf44fb8442366a273c4b50731119625484651a25138e23584eb08c5136e153868e89b313f431f44d786e602542ee44cd88160ca2264cd8b02f51116222801e80d7110403540d181a207f401b44638952118a044c0890816101c83044c1880a021a25fc83102c912d624e869a893f435407641ab8356043a018c2750061056619d81591589126e8058b551f7512661d88372892f1a9c46286ae892b0c6c68244818962045223ac2df04e11166295853108c51146149868e8893114480243bd88920ef2228c9691f69113e32f84fd222910f6324907a886b19643b6442f8b8e1d7a181c83906050e4e2218393073510b600a80111d551046235810087fb3d4c4c18fb6878716c459643bf802e2b221dcc4bb07010ece43186b30b4a18cc31443a9802e004476943a1835a0e020a6cefd029a3d1a1cbc399073a12b4553439387660dca1b7c1f503ee0bc21b5c1f503ee1bb414582f081030324040416b82d60b1c626839a86d32a348c386e286cf0fac2f643538cae1c74342434d891622ca090c12120ad0d2640c8845231a067a1a3c30b05e10d162e6886a868311cc2478618867b11cc6ed4337809a0cd62e68a80866334944508aee865f012c3b0432d8096101c4ff42d181da039c21d819282df05bc36882d117010cae1538cc4820712340814327893e2e9a159c66f06420acc389431f80960c762038307874a27fa182c45707bd0c0e40d82588603083c79042ff891e1da217dc33515e50bd6167802f21d10bce1ba91668163014c05842cd86b20b32170c5cf0f210b4e3f981e4820f014408342b7880a2c5a113c1e703d207ac11582b68057089c01542cd84ce2242161c00f1db10ade1fe8d6706850ac60f4882b0fa60d6415442ab84f24072034c31b00d10a9656a82f0853713d428942978b9618d2140c22904ae1f1a13fc5c710d509f6279815084d7193c2da426584f208a2130c3750cae1db212ec6850d12137c8f842559e163c5c16f8f2680b3178c02c4253847203146b64247854e0452122c04707da277211bc2870ac908a60f6800f03a508961ac8d3a844701341b4420788fe2c1a0f0c04d1875076600887ce839f173453541c5875625820ddc5750a91023e183808e8373172437241b7809a2bfa0dac5c70b3906360c68194803f16bc00f41ad802e1d720cfc017070506762e98b5283370b0c2f04197883a0e620cac52b189d00b60168e4c804f009c72341918d7a195434183151641061e10186c70b6d01c603881e482db12344c04169896a1bca0adc6af0d521e3425a855709b20dca0abc32105ea09b40ab863905c1055e136829682a3089422e414d841e3d5a0a1c4d708a20dca090cfa71fa6000c83340798156107c03c411d86e6071426d870c82370c2407340f58e3a0172060c71f0ded023e11485270cc901e620b83728043195c2e8859917ce047432b87190d0617441ba8377004201e40608ac1011e121407a8359137d03e62bd858307f103d61668657098e11dc35786cf0af62b5a060c11b0892113a047c11d0042023c19b89be811f01e432b871917ce1a0c08e80210622175c331828f05d243d41ac822308ee015c0478bb507e603a409086af0171023e1bb8375011e13646ef810d01be030407a898d06f225fa07ac24b120e0de448140798cae1c645f38683059a0474188807904ca0bc488c8490811f25dc4c3837912cd01e632b8719023a17443018079046a02f42dc844907f214ac23b40798e32174430186570d061b1408e8be7059a050c07a85b9077201e410c83f90a5630e203cc6570e321a0c2e8860317ce0474362814301ea16e41dc812100422ed42cd83110bae198c1ac822300ae01e436f853d08ee15442a986f7098e0cd4047824b131a267c4c888ef098203e207ac021023a1c642e88603176a195c34186c50b362f9c2eb86630b661624888805707e601e436f81210a7a11dc2a880f50aa61bdc19a80c1011e092c4c6899f11de132407cc52106d5023e47b890f11f2241448488fd01f2023a0a1c5d10c06050c2dc858922321bda0a1c37508920efa010cbe7023a195c38c8683059a17440a186030042174438c86570dee11dc173852b04320fe2010c7190ba2195c3418be7059a04740a1860307e61bdc1739111004207920a1c5d10e32195c13281398b161bda08ec6570e321a0c2e8860517ce0b3408e86f706120ccc38382f903c9048626c84770a56153c1b9411f801202c4055825d14f104762e887190cae2f9c05386f68237138c1de40f78a56154428540f58ba21c6432b84770a0a1bdc079c30921e903c620685c904420e4a06cc4ff08f6118a063c17109620a9c3e285b30d590316151829f05e102fe2258d54817720644228994813f1974234408d874a) (ReplayFast.packedGroup 6 0x269419783e70f8e13c2211cfd515ca3f947a384231f0111e60268285195e121423c8f5f1eba3d3c79e829505be27dc8e48f590fce14743f18eb888f30a1435a804d097a0ddc19a851d14021db43a8849b0ade18fc23c84eb0a5a44342c98689051a0bc411f81e50b5e19ec317449b809a126c77490130b72412224dc04d0e4e260c2118ae909350cd602683350e5512f630b84bd0e2a14748998a010ae21c5a393cf891d8e16e47ca44bd86ee12f47ef8fe51e8e1724205804b11c60fb42a3d1511e1d12f614283770e4e3d647af8f5d0bb60d14215876503d645440e98efd0a8e12f2393c7270e57012c2f090448e4f012c19a471589521c541ce47258952110c2138573034a19b44c247178e2e0dca390c6cd227247a238bc1770f9913fe27f863e8e2b12a430b80d901291c4e35a868f22a634ca28ec51d07851c261f682ba8d3b15d434e4151890a0542067c0cf01511c1e023875e8e0b40a401090248de72704813413387da04ca292cc050a4a1a62378d07f1e391bb68bc80048dd7122c0a846e588021d7a2dac4a50b691b8e13c8f948da3011c78443d98da217e21e9c3d907a61cc236ec37522f11b5e029817314dd127e0d08123093e060a368c46b08e6023a367c0530a0a06a40af46c19e3617a480a46bb81921f2c3b545c389b2170c1ed46b788022a02356c46b1a3d1a8e27a804d00ca406234cd01b208217a46d783ed1e411a56235808e8d27001c4ce4683a0fe3c221f8c3ed1b5d083e23984288063083c1f880308bdb3d447a985031e790fbe0108f56865b2e1c8ca8bb2860b101c02583cf000e0cb41a7883906f20c12047d01d00424062033c74f0ef6001c43f85c707de083c2f689af00ce09e404746038ba2008438c8c2b0c0519fe110834c8cfb10042db41c3880a070a33dc4030b4919e620585cb230919d61d2800f000e007440d8485239e13f2339c87715dd19b62548caa8cd7172c47141c18b8e0702334c42f2049034e3c985430f46155406984268ccb01343af455d8aba0082327c0550015192e2e5875e81db039c0c980ec806300c43a745ff80063e922f0c5cb1501166600a875e8b13123457b45778aee3c8a018c031135d128e235847300423d6a093c4a3024e06aa2bbc0211e3d15b65dc901c8acf172c2ce43a7874e2d322afc5cb0abd026604c86988abf10142c8892b104a45da2a5c2210f7115060238f0a83c7082c0f14481820a0a9c4be84810ab247aa29bc29513e105ee245817a8a3f003c3af4465890a32ba1c4c5e11f810b3632f846483331d842f240a1800e209c3a790870746263c3af40058a6e3eb4050856d000a193c54383891f85001629b85410ada3eb400b80a10aee162400b8da1000a36dc67882411ade0a4c14f81eb0bfe01040238891059a3c2c7d980c905e20864309820b05c209d40cc90ea800b15041c385ff1f8616647de84f30f8a13142a58405000a07ac1bc851f0acd14de7d680a10aee15b42af85370e8e193a29bc55f0cb60e1c22a8da10a6e174c6db8cf1048235bc4418b030c6216bc17c841f22761e3428586f5061e1f9229bc55f0c9614dc00b83d71ef9193e29b8a808c97157c15385670a6e1a3c5408a870a8a3b222bbc56d01423eb42bb8fc1002e122c13e8fcb0a8217641eb84fb0bf611ac7bf8ecb04ea46aa2bbc55f0aee3f02324c239214515de29b80170916164441288450c7a1764456845d08d613ac1e48fbd1f663efc3248fb887930e8c42a83c90aed192632b8017215217ec13a86870d121b1c38e8df722320bc231ec48b05b902867d680a11f69132602583f5899216921cbc3f5072d16e613c800f04ae17921e1c2051a660edc3c98b3b0b7103560cb80d5078635ba316c3ed11e50286316856d0c7a1d1c2a08591108a02847e1463d86ea25ec2a08591108a2a441f6863d014302846c58c428c7b17a4786463987d610c2316c56d06ea18b44bd85370b222aac7dd462d961a3ecc55a8fbe8c531c7c6f081350c0a0e7c0f5820d0f8115b62b68fb686b7171c1ad462784f217ea2b3cfb90ace3ef2310c7610fcd15b62b683771f5a25ec2ffc541150103c620380f112561214275809e8bfb0e8c00b8a8113fe0f2c378451589561452266c04b099917ee44c886b21322caa2fac29313e117be0258a808bcf09e419785e48bc709e404245e19f721b8c7df4397812a0e5a2d3c2050f1515be32c85a08adb3eb42d3856f0ad9177602583028b6f0cbc2c8456d8f4e14dc00b865f1f7e3ef47d982790ada16442078859065e3d122b7c65f0f4e172c2b745a79f5a3edc3d38d170b4e195c2b74459a152173c32090d70f3212a417884590e4a180a042c295010916d61b983af07b516ce20289208b5b218c3fc42658b56099204bc293012d16ae3b2886a8b4f172c2e38fd08b4b024c1f245998b323df22cec405036516667e18fb51a3a3ef22c4c7470ebd152e7e184f30a9515e62588b108adf3eec2b6c841106621a4843801706ee14fc2b64303800e0c0a2b6c2591e1641fc3a3456787462d322b0c5cb1f79157e29d846b08e600847df455d88d625aa1c4c5cd0b22424c44c90b310d2421c27983eb036a32641c48c4284fb173413e454d8a9a0e6a2abc3ed008e2a422a6c4851885152e4e78fbe84fb122c13e454999be2aa417041c187d607022a3c6590a7d15161d287108a83)) (q (ReplayFast.packedGroup 6 0x171c0518b0d20a9028e01c8b0d0bfe419203ac635161a21ac097803900ea005c1fe40759e963fdc2668ff4807301d425480a308ca00e4166839d08360e4c06c8005009a01bc1428b850c7e0c0a051c375001601d4254839b073a00e405180a5021e00d40f244658db60b3603a84a900720e741cd8985083615ec21d84e510922232142c2cd00eb0a1403a4463808e3c92227cb270eb505f60be816288572c3479143db8b9a3c9a1d6c5e91a15050e00a81428713011c479434387da0ee212ac9fb0151084e76387111f2104b64b18b310b2103861d9881280eb00e40708075083a084c06a407580ea403403a8f9301c201d409683890c2e15bc2d3806f1f7a4104771804d0fc611e436d8fde825b038403a9043025a3ef40268255208a0b7c8e487e721261f8c0e8855b1dc509562e1803881c300e45a88075201a0e2401c8b5100ea3e4c01c8b5100ea09547de9045208618fc070425584aa197c01c8b5106ea410c818904121fe100423283ac84ab2c3432f803916a23ef481c804d06b632bc26c83db00dd089e15481a702c901d603a844e82d717a42ab8f16825b11ec01c40758072471403a8fb302d601d40968fc1000a2c8c2e5829500de14dc207827510ea13fc316825482d701d4096888702d6118c7e58fc91f8a3f1c2158899044e07ac44f82930686461c2b4416b825a01d430686b5000a17540fd8d5d09e205aa231c12d110e01d47e0803906ea14dc83f825509fe03f2096c12d089f01d41c48f7c87b7129424e803909320f6a0b5c16b15f504b603a8039025a47147d9412d80ea04b47e08389a38a00e2096c12d0cbe140a096c60d0cbe01d401c8375089e369c87f812d03f6185c57d85c30add04b61ba8295025a197c1ba803922f211941c4444f80720ae68e2800480eb0ae403a85cb1f123e5c7cc82df0e5e13e437442b98cbe01d401c804d06ea43fc1ba8f9106b60054341407580ea172c0268b2305710ec679380fd802a18b203ac0750b9600e407e904b1fc613e400b849b08060e641cf81430bd23c920a1c3ed0df62a1207ec0750286013480980fd1fa9050e03a85cb076219640a143b1852a14dc2078ae505be09e48244143807217a403a85cb025e14dc572853f04a901d632f812f0c1a00e41ba844f195e12d41ed849d094a050c1b980750762010487f8401057301bc3af4235a26e43a20c5c5190c0904b632f915521a6243423e812d0dde08d20b0c46b225d0556310827281fb172454040e185be14da04ac267010500ee00b8ffe80731b2459186c9012a0554227865f057232bc166849d094a0dcc1d88399088e00e401d88df022e07f423180e1000a03f400b8f4681fb32bc24280171f02005c0c580fd0f3e27547ef40e1a3c6141c2c580e102c1118e0d88ced06aa119a1dacd171dc5056616a89f0812b0a1404a8b23012a0dd433e800b09521b6c1cd898508761394311846302b2043a04ac7150cfa12a41ce809519aa0ed433640958952150c1ba800b00aa025439247159aa60ae2384c01700223b3a33ec7090cfa3d1c00b82b88cfb19f4384cb230d9301bc15c467d857219f400b8f808cfb0ae450f82b9002e00042a08fe51fc6471c14a800503162b9427c8866870712ec1c1467b841a1c2231fc5cb0b9a4112317c5cd209517b62e585cd2005177659a85908b6b17347f245638b9a36222acc04700963bf2287c2f104760b4a1daccd70ab21e640d74369910a077a19ac1e903ca0a4c0f58368812b03641ce839b076a025215cc2b90a1e0cd41ba865f21fe3d5a287cd1706ea197c87f867c88eb1f8c2c842b9850a0ae47af85cd0b22207c3b0433586ea25ec1ad42b985720cd4287804b08ea138c3af4475865e012c23a8007103621e42b18b230ebe173482590491dd20eac22f91bb07da07ac05e8f268ac71d442c8447580960cbc3f3847506b640ba23ac4750b9a40da23ac8f307da40dc78e8875238e09d423a8fb8866b0cd4287c32f0cb21644281c5c10b410cd619a85b709c717348094335865e1f9c3e3804b0ebe173482483350bbe3f9219ac2791fc90c0e2c888190e6a45ec1cf84030706138c49542b98db60ae2022c375008a002a15cc2b90669008e0118f1685730ae4281830300963d3a281c2b90f4e402a15cc2b90f4e140c1c38f910cbe11542ee85ec85731e9c15c865f1fba17747a342b98572140c28780050b8e1992287c507239612941818041008e012c55681731df90c0e32f830285731e9c1e183750a1e0014142804d057245542e0866485730ae40428efb0b7241b2287cf571dc2012c2dc8b372075049e2b98126887b005428743af875e10f2156c0510ac5055e1568156844b0d5c11242c9859e0b222c9c015105915be39086c88a83005c44444ff809a150221ac377086913c61bb8cd288e3174461b445f802211c20b4c45f02d106de2e681b6827f004409f44bd86ae23d2046c0110119126e02685a488f7196427f8caf093a16d223cc2790bc9110e16f8c9f03a10cd625e8005009a0cd4254839d0806110c7f285cd08b313e42d2444389520e6c1cf839d0806110c23c8a0108b211ec23184eb0ea20134495447988062c04231846b08f241142e58b7488f307444178423a10e067a19ac04d097a185c21184790cba196439083351eba3d3c79e85e31eb50cd619a851d0936378409a839f03d6) (q (ReplayFast.packedGroup 6 0x3c6c1f680751ea6052c0c9c81d01a9052e01c8cdd13dd01d61f6804d00720dd42dc84310ebe40a48128bb91829015e01c8fd900ae01d42f48f5280eb013401c837504ae16e419288b90eae40a457487ad204a2ee48168c1509f20b7c373824b028d00fe8a88f16806b2c8c01a80050dba0dd401a800522a2052c0308fd5002e3d3c2ac8f1707da00fc47985f90b8e33d4239900b0e16403a01fc37522a2018478b83ed007e4044804835b00ea073c805900d20262ee4807847306821acc7c4835d15aa1e6413a850f02ea29d20a5c03900c2401a05dc295091e1d6c20886188147454478d407b89e62a12030c03501460184591800500f60dd48a88b2302960dd48a880ba82970dd488485411e1e17040cb407b964601ec0024143808e019a03dcab500f60dd48a890f3008206642e087ed16b101ee1ba91090b820dd48a890f30082083a030c03f164601ec7ed807b06ea00d4591800522a2018405d4121808e050a05dc5410b6a0212030c07b16460182042c1971e1d01861ba8035000a454401c90f300823f8c2a08f0f06b60fb47ee8b0d1fc2018405d86b305fe225c3378f8104ea2684091814b0326039a03dcab506ea00d4591800522a243cc0208085044617345ac863f07b6412c1f6807b024233aa111d0f30082066600b81850761050e27983ed0286461c1914085807243cc0208375156a454459186d3154a083c2e085cb0b422cbc32b90471e4640ec1f6807b1f2a268456a812302961e6424185310a6a0664287407b802e123c14a808500f61efc46e420f802e18b42158017154a18b478f418589e60fd2090cad502461e64287810f82ea0a3407340a3806a2c8c00280a3030a00e41ba85c10b9a442481640a39646028c5918035000a061408789e1041d043e01a800506ea00e48a8812107da043c60a8055161a00e4815837522a20efc879902904f217cc042881b1f1a0734235814a841f00e466e418580722c8c1ba9151077e1b740c24199919a039a0cbc0470c5906161ba803922a2043c01c862d1e35052628087e4824f05dc07740fd808e03f2090c0391e35043e02580471dfd04266de8270807f0eb401f40d988e61a4a069c279033101d6205866a808b013c295852f14dd00d601a837500ea034c02280d9083a065c5c2839f090a230441f883d210e17a431a85c101c20f6c3788d3104de3c8c1d98f2481c300546a740d980ea13d401a83870bd218d42e584010c7e3c8400a83ed0a49034e01a89e100ea00d42f484f5070e150431a85cb080218fc586869880eb00d401c8375070e01d4069804501b210740cb85cf073e042460a86c1204617dc130801507da40ac81480e1070104260cb839f00720e1c36080150685036601a803919ba013407e80d881a700d44f08035007233740694075806a01d401c85e900aa065c1cf804d02120fac01c83870b2220641c080150d8104262cc8f3680eb00d401c8075009a40941f585910652206420180d9002a436c1c040d980720e1c36040d3809a17a41df875e80eb172c2e39064806b2c8c01a40558b8e409201ac055006a01d4271863480eb00e4803403580aa01d406984f5009a3f942e682df0716341c3d987e9029209cc0c4829303ce00d4086810e81a701b400186350ea23e64097812715aa170455a83750c7e2d643cc850f0e46193c10c83970c1101d6051833700e900fe01c8543076e1e4c28e87b70d1e0814699810901a600fa03ac039205901b62e6863480ab015468d807500da0154250865b06ea036447390ff0b96171c80040d989ea196c026837500ca0364258849717723d342899000821f000c7c040d989ea088c0018f8505363cea03ac06d00aa0dd4137801700ea036414b8f6281b30dd414b898308522ba423990551772415a03ac12f09020a5c0018f9280db028c02a837504de00e400b812f07fa2754813405580da01542a184ad0a3a1e4c2a1842707860dd45dc83ae80ab01b403a810f00aa04bc0938ad50f32143c2e984f50072270c0c28fe11fba048406c8f0e830b0dd432b876d1fb90156087806d15aa1e6428780750ba604bc09380391386061402a84f52016403c09080d91e2d015656a87990a1e174c55a8ad5024e00e41ba80552075061656a87990a1e0d8409383750cae1db41f0819d09ae402c56a87990a1e0dd43278017030a083c1a4846b1a41083e2f2827514e9043e03a810f041d088e7f585131e91083e31a85cb1fbd048600a83f0821f043c67a8634821f2ad41ba86350b9641045dc840081a311ac091870c80eb00e403a9006814b306c06882f080eb00e47ec806d00ea029456a87990a1e013455285d3025e00e40938375204a0156005805501b31c7c091870d1316120c29485310612233437e40a5814a005c01c8cdd0c4d029601c902880eb00e47ec8039009a2c34552902480db00e43db806d1a6201d40528a1f1f1213d4026820f078a416a052c0031f022ad47ca40759a6200e480380391f1a00e40268fd90072005c03a906b0bce3dba03ac5e3205101b603a8039009a029406c810f20ae3fac449801700d9043e27a85cb044621ac4b5837d0ad5036602690510bc23fa2052c039025e029427a8003052e04847d48f851f4611cc13c87f6814b01340978039014a3fdc0908fa120d2005c2f140a5809a172c54080a380723f6203ac0750b96) (ReplayFast.packedGroup 6 0x2c9a1c6c9cd1f150e0602980b1015227ec0f241b98c1a06841c6838103720d9a1c0c1a107020e4e186826b19550e061c681a100a63504338814b04720bc40ba815d02be0b541c0414b8fa602a4065814a871b068430680530c92435c6a082f102ea05740af82d506160e040dc8247095e14242be87a90a562fec440438184d627a414983808717122c202846307c90e062e589f086cf04143e286710472082a1aec60d0693024c7eb41919b4219243b3819105e10d0e0498fe51faa36dc678829308c23e0219bd0271176408a0cbc2411a66065a191cf971f3220dc7c9425584aa02c2186c1a100a62dfc0af830d22320baa067c239019d065e120882b1ade36dc02982b107f60c8c17082a906a2107c19d81968647014c0d0829b015209ac0178848856335bc12080530fa60ac41338dfe860734cc11e868f040a0eec09b85bb0d860aa217fc1e50fa6099c05642fd89161a5a170cdfd01610b362468394853705942bf815e825b172c0964037806e44dc178407180e209a421b4297887601aa142c5510a11065e0cb8222850311cc21e4277854e1d14082419d80860672135c54f0a1215ec259424f8aaa06ea049c0931fbd043e1d1809e81e3209c41c881b0719024e08780930cbe0ddc0788f4700962d1487f8fdc81e3101432f837721fe3f74194804720fe3c3a049c5ed0126043c7c08fe51faa093c7a3840d123a3f8c02580f0849f0ddc83f8f0f0a82011c1f680070c39027e3fc9079072247441c14093821e3f5404f84051fca0ddc04980050a2a20a47f140939e8e012c8a88f0f0a82024c61e409f821e0ddc127809f09d6070c02680470a8e0012127c4051faa3f941bb8fe310521bb2124c3071d9908a683f81ac83fb12ac082809f19c2091a087cfdf1fb2043c2b38f80839f0a646d641378d1e0b1c10285ba821f3f642e5810f13e63eb2087c5cb080a04dc08780ff12423f6a07fc1230d1e081469982a101fe00da087c1231092121456a83fb183622b40e782f1021e3fb20e7c1a10246060c14982a1053a0fec3a5817505e106e609182a7020a1f140fe8c1b030606841214137826e3f7a088c485022104de7668405026e1ee2088c2a702221f120d7c1a1235a27a20d5c3a50705065622681951755027e255809e833b003405a8d110ea5055e1f3808080b306740268005008e055c1ba9151001e17ec3fc886904ee1dcc43190a7210e3c740078029233601620abc19d009a011c030815682e305c425882a7183d067602b806106ea18d43af800522a206b20ccd1790c6a00120abc37502ad062e2e68ee882af3abc8a88ec8822b13cc26440d58bde3d6a04cc70106cd00b602b8ab5002e00b41ba8199013217042e685cb1bf62cbc89980d50ea22d6440e8f5f00961d5c3bf8157000a454408a83da82af001c41c84f51ab612141ce8a7f0726100c42b83e707bd0356016809900ae2ad42e585cd06ea37ec59791330b8e17040cc80171a4e40ec320881d237a06747ad804b0eae0f3c3bf846b01aa45442bb81158cf6062a06ac057156a20747ad804b002e018400281af0006356c3938485073606ac08a839f022e026c0f5802a813300b40cc8057002e166c31a85910ff222642fd8005108a266c20488b708de11b406a8229039e335428f804708c61564793881d09e63c844e6872f0eb206e40ab809884530dd45528711008e0e7c2a691511e4d073e1ba91510452164454883ed1e3d03560cc8057002e16441978ab506ea09240e78aa301aa3d6a124c0570c6a00141ba91510bae005c02b8591133611ac55a8249008e15da124c51f0331073e00b80570b22266c23585fb04ea0cbc31a8005156a0dd41248aa50e22011c1cf915107321b4c0e78f23082a195c13586890d8a1c6c34d424980ae18d4002837522a2147c114c0471e3d073e2ac81ce844f162c69a82f08447014c5bf82268187011c2cc402987561c440f685cb138227543fc877710320cbc3b2886308be03846ca82290b520fa417e863704221f5c4c980c30051083e0268760839f16445528a9107da088a016c20f0332003c02b8039156a073c025804708c615646ec8f1d005a2d441e781ed07563c84235846f08da1c444e089d50aee1ddc40c88450eca3c9c014845f1886365412784390912226a111cf011e062c3478341cf80ae2ad40cc8aa5150217342e581cf001e095c14080070e9e1f1c43c827710361dc402c420f903e015c55a8223154a083c2f485db09a23d6c1308f56841f015c1ba8635041d088e0cc800f0096095c2dc87c70fce21e42ef8277001e1d3c3b8800710361d7c2e685cb0b8e01640e7d033205e2c3481b4059801e07b41d58d9508be00a42d480590fd609220ccc05700c206640e780471d5d06660cc80610bd23ae20ccc057009606640e7c061156a073c2e688b11dca2c3477441cf80c2164454883ed1d5d06660cc805706ea073c107d1510009073e0258061066e2ad41ad8ee91dca2c34770419980c201ba0c5c64103160b820cbc5090a5e05720a5cc1d03c9028e026851e80af00e401a805706ea3f640a58f53032e175c06a80a2832f00e47ec8375204a2074051c197008e028a0cbc03919ba409c66a8f1b07da2aea0a5c0391fb23b741d4804b0cd2012c01c83750b7240a45dc8c150ebd01d62d5896c80af00d401c83a9000a01347ec8edd00ae))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c0ba8079026e131c88883150532142429586090ea203a203cc17500a60a3410380e701de0bd4294811b00f102b680d81770ece1a3c178829302ea082a035c053024e368425f81a900f6056400583fb0b2e165400d80d7048236dc6b782d3052605d40b182d506120c2c18780e701de04ac01780ad00d618243a889f081af056c14980c502ea058c16a830904e603bc3f3846b108a406c06b8f9282b306841538182824f01ec029800b07f6006c0cb814f0972406c0ac84eb050a4774093816e82b3056480d416f82ee024c347820505260aa41608f930416123407289431266072c49441598c7e08aa0a7c1a1072501ee00d807b02b236840a7915102e603ac082d1510b2e05cc0d08671020a0a9c083836704a61aa418486bd026d053e27581ad040205bc1208db71ade0e0414981eb0312053c136827520e21f7c8538271037a3f5a138c1ad059a184c7c0426d848220ac875416fa03613ac04981771b4213ac02986490ece0ea4178817504163e4c246845d108e1fa42f9826d02dd082e7c9848d059a2cf40c48ea68403014c0d08671054e33c412383671ada12140ba845d02ba211c16a8309061e1fa448d816f01263fba0b7cc512081056603d84eb02b209ac0b781b9050a09040f741b9a2a205cc02991dd04e20b820b7c1a11a8227a4083829305aa0bac1848273170e1ab43f34159803602e480d80b900f6006c0ac84eb017205ba0bbd031114e3e4a0b7cf93100a0e94771415983760a14084c5090afa220205cc241017206841c0407b8036014c18680a7035a01ec6d084bf035204247eb901b048236dc6b7882b052607ac309827504f2407432a81590fa60bfc1b0841705d6058c0bb837308fe1afc34341599b42014c324891b05e20c3c18d81628213014c18680a700f6368425f8189003604240ac816f048236dc17f82930806162467580871e1105be31f903102da3e4a0acc0531b4212fc0c4830d014e06b4324876705e205d40b182d506120c3c48d81591b6e35bc14981eb04e6184c3f08279223e0ec20accf931dc6161c820410980a6368425f8189061a024c1208db70526042413982d502c605d406290a905fe100c7ed85b5124104263f0911f02063e02053c17317664464111407b861a006c05c8241203618fc7c9848d09f63b8a00dc0530036002c2cb80a707f636842e5807b09d6056401e82f102ea03a62c8896b02122114235829308ba03a4077848502560a340b786aa82b301ec275801b014e0fec6d085cb0ece1a3c178829302ea042209bc0ef0a52167a084c40f176e25aa03dc0530036002c2cb80a707f636842e581b9097e056c14981370189006e0538da103720d7403d801b22a205cc075c223053214242bd8529046a1cca00dc60d050a13ac6d085cb00a606b40dd85090af615f40bb852b0a5a14a411a80eb04ea236408482ff0472006c328820b0c16079c149839d1512350a084c1ad09d6172c32483a9073a17cc80e8847217901ee0538da1037201ec5d98173044501ee0538da100a612fc2e581b906ba06b403d810902b20e5c44c86552132056c14f820082b30d740dc80a700a6368425f807b0212172c44c909904020a7c0ad865502b1080611c805304a6082c0ba81e7159a058a084c053035a1d9c129817502c60b54184830f1236056480e827908e631442f981090fbe206c35890a718da24d40de4159835a172c31384a71f2901ee02981ad1b4212fc0c485cb03d2079414981eb02b2192417f84030402405c1cb88410caa20cc29083ab1de601ec75842018b121fe483c81e38f723b1a0acc1e90526203c2e582f1026f05d40ac8162824f032402280ab8156046e0d48508814f014c0f181b90c1a029c14291dd09d6172c1ae8137007a046c0d485090a52049c13a80170bf5046e02991dd07f6046c055403da26e2364100803d0aca13745c0411b85520bc40f38175005e046c0ae41378d1e0aa409b88d9073e1594235845b084620f2142c7a90509078e05381b906ba014c0f1915102e607bc11e82718446041c14c809d0a1214ac03f422385d60c2428d41ef83d220ac34883510676041a0f1c5cb035a06ec284857b02ee14a411a80eb04ea17ea0ddc551037502e60f4869106760e02053c5cb03720d74306805303c6002c2cb83fb03de088c11e84bf013a00dc1af81750552058c16a80a705f60d2c07780e708d602e4342822b12d613cc83140378fe600da115c05300160fec111823d097e06240f785970ff2164444c911f108a4264191829303ce194c3f9817502c60b5405382fb04e203bc073846b0172176406b868513a5088e0f4882b06a2088a0f7c0530d1e0814699823d097e0aa404e81ee83c706e41ae822b03c6069c1ab8bb30d020baa1abc35d037208ac0f18189075e0e520f1c053097e05941ab8359066608f40f1432382060c8a115c05304562ecc0b9911902be1a44175809d061601da115c6490b96014c0d683ad034e1a4411583af203e0e5c7c5838d052a210443489f1116a421c16a816302ea0bc410181870d8e18cc2dd861b073e1b842d183a08763040c7ca43af835a18342538322875b014c25f823d07010ea60c8816916210e76313896b0b2217ec235884504ea1174242848d073a19547ca439d8d5e1a9c0628ab702ea03aa1cbc62720390e563068d371f16226480f848f052a) (ReplayFast.packedGroup 6 0x3b405fc0bf0a7503b64e780e7a08216747ca40e389d6008435e891b08d605a413a845b16260d9206bc05301cd02b6029801b00ca174407580ad048236dc6b780ab105602c40548293082e107c133858b0536057427585010b1a18541588033005e032407180e51bc61824365871f023a13a40b1846b08b6211c3f48e9f002e05441ea8f94815b014c03280eb003603b40aa846b004202fc43580ad0fd2127c00584b90b2e0fec06b803d0b1625641a5848b208d02fe2e58a7a815b05bc00d8591104a049c2c8884521260684029814b017e08e4056811882ab05442e59043028240c20a8c5d9099640d2076c0530036056c89f8d33047a1a3c0a8815506060aa489b88d901d9056e0ad816f82de33e400b84a682df164441281270b3a10140f140d785aa21ac3f485d115821c7c0b180d71d3e0a4c0f481e7047a1fca06bc01705aa164442284a701ae3eaa0b1c3fb1a820a920adc64900a6068486b8d41044d055632485d121ae35042c580c105e102b627580ac82a31c6432b85d10c9205440f382030271054638c86571506162c560414f8ba2195c2488719033603cc302864104b9051658182f900bb1c7c02e412b89221c64174812b0ba212444df8b1c82571c7c24883091235046e23586490ece246c2c58275237217cc27587ba820709e459f8d24814714140d7406581d6006c03282411b6e35bc2e9882b014633c4581877d0c6234cc13785af083e44ec16282f309aa064438640a38ba609040618005014634cc3be40a3809a13d405188b10b8e003c0bd903c814713d437580a31dcd030e0558053048220ac6b780a904ce162c0ae85d3018634cc61481750a1d030e120882b00a635bc05482670b1605740b9838080cb03ac00d80c30206001427a804d0386019481c410388021644422810302561644849859d080a3e440da82dd08ae13ba081c2a70342091c12d848520e602b2061c0c3000a100427a804d0dd6070c82140c3880203ac00d81030186033c08d812b9f26005c1eb411b8b3a18f47cb40cf87f6014c0d08ad51a8205e2061c591108a424c00b84a7019e030c79040cf80a6101408c811b09d6068406780ac8207100400d8591104a049c081859d025602fe0d080530252041c05f814a82573b1c1d28212825319240d090d70b16041a081c4050b22211484981ad094e0464275811b16fe0b544f88293020502b60d080ad16fd049e82182091dc5046e7c882ed1e1104661c5845c81d300f4178817502c613ac074409d87f6014c6d087671a66081426d858b05e205d418186cf02c60574280809d0d3e0dca084c173038e44dc875410583420d9a081c1af049e27a2075c01b012609046b781eb01d6040c7ed8b030c662d0412840ab848202aa081c09304821852075c0930036174c120877d1fba171c049801b0ba635bc1208d331d9a114c7f1865b19e22c0c32385af0b621a9c3c683a507d60fdc39f40e7834234d206bc48b115102fe11c80ad8ce2162a055c1a11bf9029e3b382f08037029c03c80ab0036029c002811905de02b405f8db70526013481690071e360b7c0098154815b0bbc60a8119015a02fe83f902d200e0b7c27c895a815b40b402690151e36409c009840508b102ae7ec80a7803602b400d8119017e36dc1778293014e34e40a2844912b641fc8028f1904e62ccc54240a7814e006c05f80051b6e0a4c05580d719e213dc00b804d08423e2416f8273041e1f9a06bc01704fa083c3f38b1f202102ae053801b017e00140558cf101ae000c7cc40d7802e16147c440ab802e13d402680aa817f0d2431f801b000a005c33240ad8326001431f8634815705ec82540a78036029c00283431fad029e00d8fe51faa3f8c7eb8fad0916024c42c843e80f73b6c22f901680f3015c803404580ae3fa200dc05321e60114029800b07f602ac00d8079019205cc36b807707ce08347ec86bb002e04ac09480d7170e11ac29883850b3e206c3b2920503d635bc0f281e71d0e02fc11e85eb077901e660a83bf1e3640541f684c110aa0cda022c01b200e006c022807900f609046db8d6f10560a4c0f580a702e643ac13a806f0c25029e78d90151dba0fb402381d880f701e400d80ad22a205cc053807b1b4203aa056cc151e36409c260901480f3014c0d0830d00f209046ac87991056052c1c0818d0c92041c1a38bfa80f30c340d0801b182a0a140568079020e09ac16a85f513d102b60dd8108808b3f6400dc05321e6006c02280ab0159035e188870f05e21b7c88c8298815b401427180ad1f1205b48068241017334cc80440ad8ace3e22055c159029d01ae7758f29048a4132022c0451b4201ac8a8817300f203ac0534079820a0c32035c045003601ac8028709201a09041c0818919e236dc1498f89091a113c0238f1680d7006c802801b00d6011403c806b11321e7485980ab015a13ac5738f88815b19541d6818902b60a4c0818f8881573b6480785871f1101e60d0830d048e13ac0a840458036011403c900d04820ac4415864903de06841868d411ab2041c178818d06162fea03dc0a7050a06e2022c01b01720114806407980360116802804500d7172480940458ff241e476c82092021006e029807b00d6006c06486d7008a0634055401b80d613ac03d812702b23684029800b07f6165c2ca801b015a09046db8d6f1a66)) (q (ReplayFast.packedGroup 6 0x421c016806701c22c8477083ab205d02761ba802d01aa196c6fd408181322c340408f3d1d8e18e47c840999f2a0206039802c80eb00d4018c065202a3d44021801307da00c41ec4073818e05c2032c0651a2e197c01c83772036172c00b812d0c4e15b480c40658072012c7a84031802600c201bc0370036345c032801b006e197c01c80732036172c29f84131e3101ce00d80391fad019600d80371a2e00dc00d837720fe47140398065000a024c4358f21002615aa039c01b238a0ddc83f84ff0abd01963d38400806f00dc00d8039200a00dc271801b06ee01d403982411ade01940f5800520fe21ac2c887652126404c78b81d112da100c128900a80eb00dc7ea4073806e01cc0328005009a13e404c4073a02600de0398d6f03d636dc149803700360ddc032800500ea10d40408b5904f241fc309801307b502064f8907f05be028a03ac75113e20b7c83f903f00ea3c9a039c01b00720ddc039902120fe3c641f681e1057101ce03985d70c7e00dc00d83770b2222643d89093116e4714002804d01020b7c27c81b70dce0d2c0a383ed0495020683f808080e7006c03280050baa00dc01c837709e201cc81090190b8a4072039c63f108220cc83f80a300e60272051d0491e4e004c313409da0823c8481c830103e5021620289bc810318fc82284c11e4d00de01b8db7052601940028ae504e61fa41a28fe480cb471400d404f8342057201bc01b00720d2200dc01b00c900a625d845e8037006c01b802906ea17dc027801b005200d401b8b0d032600b467a9011201e3b6423980b30c6a16444b99009000a155c7c481291e2d013e014819306ea3f7c2e58198806f00a403c8081006e013c00d8029032610048058059156a02b481d40818052064c2008375006a08a41f585e901020e2478b4081806e00a4027801b0326100402c8ab5015a1c1c791407d80060012032c0790051013e01b8029005a064c200816b0b2100de0148193080217a42a08084806714042c5817c805f21e48dd40298052401c0178029202a3f646b781eb1b6e0a4c1208017006e00cc1b19028806f409402a83eb16ae164481188191a662f5c76e402f805240540178da10036196c0149027080a172c26088410b223c6c4198825009e41fc3dc85951dba03241fd8037010205fc1f3807d07ba0c2c18c8d7c805f00a480a80290036409c81585cb080a13042c88f1b104a0adc3dc8f8d1dba033c002804d02c6055c4714029803600a4032802f013a00cc05180ab2009028e6b78db70482174432d8da119e22c0c051864105f2094438f841f0dea142c2bd878d092d02ae0198241201e404419e8517074602e476c4033848220ac6b78db70036174432b876d0e3200cc00480a3015602a41338138813b00a47ea402f805240140148cf5005e019404e900f002e11cc1e8409d99ea006c010846b002e17648088da101ae008423580b11f1213b46d58ed9013a4022058c159015a0412032c02900360194802900b1faa02c4299900e8163402c6b780b12022005c1f5848b16ae2e7c80482051db102c632b85d31ade36dc1208da119e22c0c17c877d07521c7437a406580520194002804d200a13d404cc1c32019019601490050052006c200900d201610140df81b3104a424c7c482ed1e2e033c3dc8ed8805f024c7f340298036019404c8029005e09046db8d6f052607ac0198fd7203a09e400b86128067195c248871901e62c0c3428643003d00be00d8029000a13d404c80652036172c01789cf203900be80d85cb09ea1572014c01b013217440328053005209046db8d6f10560a4c05180ab016202a420b841f04ce162c14d815d09d6140430a858d056200cc01780c907f203946f186090d960474274846b08b6211c3f4907105563f5a051c241105635bc6db85d10cb636840608b0280530264032801b1fae028c80d85cb002e0e5c00b85cb0ba2008438c811b08d6405c01482d91db60f9c1f686d71e31028e00d806501323f5c80d901f0b96030c80e82790696103c16a8293052a3e2c0518b7e81870084235896b017f13ac23b409980ca026435180048133006c04c82411ade174c41580c30cb633c458182690efa18c42c586470b5e107c0a487e50dee44ec1d4811c815b368432487670d7a0bc414683528133019404c8fd72032133c80e40998802019400d86571fae4064434887b04fe005c27785f308d609d45c3868915120262032c01b01d601942e880ad000a02fc32d8da101a209046db8d6f19e22c0c14981eb05f2094438f879b0dee005c07b89bf0b0a184c6f186e281a3034406bc49102560d8417440d1809a13d40e18e11208102fe00d800509ea174405f82411b6e35bc4158293029e185406b80e308d60344348870d06aa0ccc19d802f052202a4077804f092a30cc37c40e388b6211c3f48e9f208e050481940d78fa6191431540bf8036001402684f5017e070c82190410916005c08140bf89ea1244010911908d626fc22d8de3107a0f9c84381cc815b006c03285d1015a196c6d080bf048236dc0a28d6e8183191417c858b018102fe032801b015a196c6d0805301d6035c07680e307f6046405f80e881c7041405f80e708e6038a08cc2e50b16031432940ed804211ac29d40e3923212342658f8e81af196c6d085d10c921d9c2c582f10e3e1bf427580d701c6) (q (ReplayFast.packedGroup 6 0xba44df830906a6181426f86430c82007c5d3407d800601e403e8664810f3cf426d8f5c80fb134c0468f3c809b007402640799eaa3d6c13c860110e50076009800f00f2027c04d801d238e1e9c04e843500c6138c203808712423caa00ec09b06ee027c03c8013001e01f421a808b0096028c804800710360e8c00e819f090a058203ec09b013e01e43d38d1500fa2a02052c2e50fc9017632d805c8147138c54040638d1e081409a82c719be42a4699807301161f1400481f100c6163c2a8829a813f01e4007801301360ddc04e843501160cbc3f387c7009617c42fe9032813b026c03c810b0f4e18fc540409b80f2004c007809b0096001c40d83050bfa408c102868f1a66337c09a8549058e0ce41cf821901c23c6a04dc00f0096178418290268117022c3b6408d89b601ca045c2050d1e01cc3508134810b1214195407d80923eca03cc07900961adc5408d170ea101e60078305009619a2030c2e52232143a026c005009a176c3af40598c4e3d6a009c01700263d3c00784070096004c02c405b94e6401a013c48d06d9004e02d80270026003c0308b371d720e9403c8659013d01e62b18435086501860308eb909a2164440c88250ebe0e943dc83cd1931018675c8f53079e11ac2a283ee80b7009c007806100b5019e16e813d0385018602584070cb20d3c242846909d616942e084f080b7003c025875320f2101c18287b91db9015e85480c4804f019c02b8013001e3d6c13c812f070e01e4434834b081e429c190829303aa074c106824d05ee0abc03e80271d7209943af8f591eaa01842ac402784f2103c43490a703a60abc1a581d505ee093419087f920f2210445a8387080a009c75c8deb1ebe2eb43b18265115e1f6c16e838f0462130c30f80850d721b6402d407d8da60b8c0138deb20dd01e62e68f5f0f4e134a02bc0671ea6003c0338f5b00ae3ae2033c00f002604bc1c3804b080e0cbc3f3806704f216dc6288e9f135e04c432585cd0b8e009c190824d05ee0abc17187ff0ff61f543ed8803042208cc0ce8db480cf012c036406183fe0ab202bc3a504f2022c02b84730b0e145c4dc81ed1036205c24387e910e231441598e9e8027004c16180131f66004c7a78013001e01242038059860e3b62009c01700263d0c009800f1d721d1c3ad874f2166421c0698f5b00b23d4c04683a51eb2333c21a8f5680b3356c45f848509163cf47ae86550a19004e007800500c201e419288390092016400980671dd1016641c8827080e016407883b480b3016433c83eb0f4e3b8203cc061001e0014192883900f2004c182902c80f30014331832510360c1476e83a509fa333c235870480c3003c0028079064a01840248ee5080e03c203cc00f000a268c3f383251036211c0248387004e01b413c8c511d3e26bc09882db05ae093415788931dba39441d2914701c2333c4e4406d863a3b92033c659009219d2030c9a308f1016620687b880af11cc27e4045879627fa009c40703a1003e0078fd700ae0dd48a8800f000a004c01c806d0089015e01a8039001e004c0228ecd1e8e01e40068f0e8027003c0098fe4801f003c7a88017001e004c69c85b6805b34cc3478339040a090c12f833f01fe1c4a007c02d1e9e00b401c801300ae00d476c84e3200e003c08a4057805a004c809402d80260164030805700fa026c55a8f5f1eb213447ad90a9005a04842bc86bd0caa245c77e823500ce148a04dc09d1ebd01f602b837501363d7c2e4802d0242031c77e8f3d22a201f202cc01300b2005c0518057005a012c29e8257000e1f1c3f3899d0bbe11ac13a8b2100f24122051c017014601e402b40a380c23ba203cc4f30b9a132202cc03900f2004c04d8ab5013a0dd48229049005a01643858750813b173402c409b8b96016204cc03d1852143a040c65701e901d611d80a680e7081404d868e80cb19048de8187043211c2021c4bd0085017636a8043807e1fcc3a6850e807f174402e4031970e13840e3402387da0fac7894013802640140098fd51e9e005c0258023161a0d6c8054023806a3b647ea80170072401c1ba900f08e600c40219009000a008c80585f70072401c807804b002e0dd480883411f12435c2df86cd007e174c854879905e2190431440238cce20548a8877f004500fe67a8599007d010e02480d8806300e48038473002e3b6405b80b3027609d48088813103601cc3b9859313063c5c0848fb28027004c7eb8f4700723f64030804b00de001c423881b132a3f84586842f1fb9004e0328013006201e401a804306ea002c0209151000a005c55a800301322c3455186e480873bf455a8f23161a3c7c2e385ee806301940098f51202a3c6401880431f16000c7da8017065e1f1c3f38e050211010e00b804b065e14f43ab80070f8e1f9c419884700ea3ed42ef8275038e0cb409282d50086162a03ac42911d61a52018c065202a005c7a8804b00623e2c001832f01763ed400387c70fce407c42385df04ea0cb416a8119008709cc149825a8063048c021901d0062019e146898a8087048c331847300863494449845b090a3ed42758cc5038e2ecc14e8702808709e400b8b3e8063048c56a80a480270194018807500261b4c03c8ab50102000c04e8b0d0086050c7ab40438026010c3a780070ec2429c4ce87e708d6177c13a80130e9e) (ReplayFast.packedGroup 6 0x741e98084803b0114042400d801a00fc042801d004a43c436d821f0086434c00880610b96158466e904120620eac1164061807e007401290f100861b6c01c90d10082021400885cb2062028480d40258036104c000401d801a00fc030863f007e0034030801d004a13fc04285610b960fb40468cdd0072076480d408d8b9600fc04284f51b5e07648208b0d2035018600f80610085022e00c876d043a308a00ccdcb0f320bc414e80188067022c0ed40258022021200cc79906de079a006c01f21e200fc04680910032087c1b882a10346043408b8d4103ce07ac0064019804a43c400c8033010707d40ed40338b160bc415081a3021a057406f81de8033009401f8085003217041b080330e3e0b9430286090896020a048c02521e200fc04280190b821e646e583710b160bc4019871f0c0a1824321808383be0c4c04183f8811b43c401f863f00871e646e580428107013c0414025a1e200fc50580250542022a012ca0b21e200fc012810d0346022a012c117141607ac028805321e200fc0458799001b021400e85db001a02d4012877304f5015616590fa807f007c200803f09a635bc12085c103f61df201fc0850022015418f803e80ab171c20087510072015469884e7207501161d2804503b1021e15f82a106e1021603e8087010a172c771801f21e207a40f3823f01170dbc1b88dd0810f02142e5829300fa062c7718ed9003e1e9c76e80871db6022c1538ec700de0f52045c2930b963b8c0438edb0f4e3b7477386db1dbe022c77287190cae0a3c12e408b89160cc2043c7a71dba43c41308b191b961b6c7728ee714163b7c0f58043237a1e643198ec723c2123c339408580fa22c2040cb23003501f6591801e80f301042ac84ff1ade069c12a407592420f3442a407389061cca036c1a7015101a67a084931ef10196307838280c700543b0406185060b240ee405d802a0044758405982e6014453b8bb280af0a2410d81de809b0bc42c58049834e041a009c4070ebe238c1bd801280870dc41b4403f8b8e406201ec215045e162c0d18106807716b42d440378ab21d7a019c35f006500b601c8090804f160c0ca402380a6477200fc0370001006e00d8000802f15c434e40138442280a007c6430c4a21b2002c4050a95000e0c28f748003004c7ea80131e8e005c00780130006000403785b506ee3f942a0840722a2248400280431fb5005e00980030b6a0004007804b080e24847ed8007080e012c1bb8093107203c40e08ecd1fba10d4045400180263f640098003002e01bc0078001003e136c7f28749091a3e0200fc5b50cfe3f8a000c5b500de000400f8407124200ec01380850e91007e2da84070cfe24847fe40178026003c1828fd88007000c00780131a2e024a001c0131fb2003c00980170126174c024806f002a1a3c69990a9047e000c016865b007a00fc26d80c502321bfc37b801f09d6141418d81b102ba014478a80230a2100b600b800f00260124203809300de00042a0802d06523f72001c00f002600140018061080e13d48658fe28093003c00980170126174c024800500ae1a3c69990a9047e013432d803d09b6031408c801f014a1bdc282831b03620162026c04b000e013202bc04b080e0922024c00f0026005c0018325108e015c02e804900c3136c7c0405d9622121446040498092224c0364057864a0136413834d1fc500fe32d85d30d7a020402b86a8807b196c3208615007e46f403a401780263f6c00780130126018c02e8387009a101c7ec8541002e05cc01e80511fc6018443090ca80c701740078013000a018c7f9840709ea000c8658f8304ee3ff2031c00f002600140318fd9001e0e8c0028049080e13d45018821104620cc85983df06fa338a031c04901420c147f9405d801e004c03783051fe6013602580a0804f3fcc7c18fff080e009a00fc5c71fb9005e02e801e8027005c009404388a2110a016c06500e5007e8a88173003e1a3c3b384db00c2073c083401f8ba6196c01e809900c2029404091bf026d00762e58f20802700747a7800f0026007400f802d008601f48e384d110d2421c026843500c63bf40998f54809b007c007801d005a01f48e384d11eb2130477e404380fa471c0a684d1108221ac43488330eca421c3e482790ab23d5c7ad865904b100b600f8d17003e1e9c00e801f009a471c32f85591eb204b47ab401f803a3d3c00f801d0026003c01680431ea601a434790a900f21a3406281750d1e0a4c7af808709e612341668421167a06240208ea680f33d7c13e8f5c80d3134403480791eaa05b42658f3d08d60a9c07d406989a2026a021c00f0026007400f802d1ea6174c04680430d1e34cc85480690cb6136c08c80c50dfe1bdc18d85050c76016602c815c80d342a47ae85d90dd6189c23584eb1eb608dc2de4043811a174c1c3803d00c2026c32d81490fca1bdc04e8043228601a409b826e813b174c04087190131026e3fc90791eaa3d741e486ea811b134c046820500c6190466f80650c0502362698387007a023432d803f0daa143a046c4d300f23d542938f5c80b301043af402d8026007402c802d001e00742ed8f590b663d5202cc5db00b1007e00e8f4f003a007c03ec00509a2199200fc01d1ea6003c009801d009a00141c3800300fa19942e984d31e7a124401087190f32)))) (q (q (ReplayFast.packedGroup 6 0x2600f8029008e0fb400e837f0ba200248bc8001006200dc02f840b1ddd00c687e8403006d002687882e707da0024018816509d601e2024c65b11e9005e00b86fc8053001402483e70f4e006c7968029185e3cba014c45500360dfc0148eb08093378c0028f310f4e006c796837f08e63ac461780891e5d00f6878858a80630d5419d8466804f014c11e806c802f1824302844b19dd00168e3801b02e60144002801702be069c013822f050601540e34027802e2ecc0b9800500a2057c0d380130342088c17291c717f634bc869807305e20a0c0484017800a005c2a98551020e009c0ef88ed023e41fa013c0170aa6041c2a88505000a086c01182ea802f00140098173007a2fec10d80170af614a43998b870f860b2c0279119045d005e01e8bfb000a009c0658017238e14241b980310506162c024822e807b001401380cb0026471c29585810a12015c476804c804f005c0b98051227a01d403f4017800a004c8e3817300a215f42c180cd00fe009c22087c3002e120c0e390ed1219005e0b9913d000a0144141822f034e08940574005a38e05cc0288017000a44f403f821b00b201dc295803c80ef01440b9800500fe005c89e821b00b201d6295821f07ed001603b801700ea14ac22683f7017a00146844077802e471c5fd808f0436016400280db0afa00f62ba8508802f00140b98051002e15ec2c187d107ee087c05e809500ed005e00b8097013200f403b80931a12076a04cc1250506071a04bd1c702e601443e18aad0a52120c147890d038e0b3c8754017a38e05cc02885710ae614140af81a50f86120c687801680e715ec29887c2809f023c00291c702e60144083804f03461f44178857d0b0604941438072812701dc2268bfa81232e1c69f81c6811f05cc028807f04c62fea03ac05700b10036006807480530034014408d801a03f2045c00d0501022600685dc810f00341c14085801a0cd2040c00d02d901e6006853880d300344fe4067801a269a030c00d081d012e006896a807700344794037801a238a019c00d137500be0068898802b00341f14005800a4542009d07f000b0ddc0404003801a012c009400180063d6c0008d0f000a00542168010802b000c7ad80011a1e1562002c0031eb639fc000400380022c8c75c800d006600541d280050b2220941c78061000200bc1c38003011200ec2168036807702f40f5803a80c30034019801500060e942c88825071e0e442428061001a001400a8591104a00cc08987f910c60e1c0018001011224e47ae865d00ce21d405e827503d6025c2074067885a15643b040619e7e0e9c7a04015800207ec05e842d001a00040fd80bd006d00160008b2300660e1c001801500de00342c888191132227c859806100ce001475e40678002223c636839f0c1e0e9461881fb1d6e3b1435887c505fa3b0a030c00d1eda3b0423981aa80bf003423a403380663d42021c06507fe15542b98984807700345468f5c8067207c0088001004b2c8c03740038002000c00ed0f106e200ca001c23f03ca00040fd8003003a2c8c10f823f04a2100c03c8f51085a183c4ff401d800207ec0f590f10086000c00e8b230b9e077c8698b831eb618cc012805f007612f2012c00d0ff241e4431806123c200943078f6880c33d9c79f8f730c1e044a01dc001003a434c11f8af90cc10096006803a8007000436d85cf0b42372c01c801d000600940f480610cc20a8c4b740618002343c001400f801a0ee2001c0010db6372c2e785a100720dd400e8b23001e07940f4861110da10643158061000603e414b8cf7130a1a9425b80190cc20a2c6344061964621b401c821d03ae021c15a80c5088a1984345843b078e00b2001c00f0b9e00740f480010b421b6c591861110da1064001839b0d4a173c30485a100720dd404581df096e233433b857b0e51000e006801d00021b6c591800f073e173c315863303ca07ac21685590076003401c80031ed5003e00086db1646173c0308067001e181a033c0650c4a054a032caf50731018611f800121e20dc2012c0bd043e21d42e785a1164608fc1b7836b119a2e0c1f98b4310d9007600e80251ea500fe00687f8804b0034012859100022c8c251806f1335009600086db1646003400e8025094601bc032402580022c8c36d8f650946009200acf5100c23d4c0338015074a0e8c761803f1ee5005600684a3000201a40fc80bd1e0a00541c14069801a128c037838280cf128c00685d880c3174400091090db62c8c7ac83c1084a183c202896480b701040084045801a164201fc18f000100be3aa81fc804b003475d85dd1ecd007601c8f5100022c8c00e8405001a152c75c401d80020ddc00e85f71a2e2c8c76085451eed007600086db0cbe345c00e8f7106ee002c0208066803b003400080390b3624844c0801d080a01bc03481f9064d0076006810e80231d7c006c01d0b96003401c8d391a2e406a006c00d003a40542e6902d010a337400d803f0db62d445769023163240ac586902914160eac3f181eb005d00360428011003a003401f802519d63e2c58684e71f2900960428011003a170401280451a722d642d0865521e6138c3178041017501160428011079e11ac0128455003a00fc2eb808f004243cc58c904700b60104247829502021d6a012c0850022139a00ec0850022) (ReplayFast.packedGroup 4 0x4064045901c8017007c1bb8b23001601bc02d401980b6002a00bc1c9003d0056012801e8023011c031400f8032007a006c7830029002636d9022800f011400687608003000436d801e8003007c00090d3042e00f42484001803e2c8c00f90f1003e000410e800905e2003c0038023088e009a007c01f0012001406e8027000f001400840018002007c1bf8017001e007c00284630ab2007401f90790da220040894001803e0dfc00285d1000201bc003860700d601c45a880118ab2003e0378010800f00041f38007209a07140074017803e002400285d10cb6005c014401d9a82007200bc21d0e3e0b9400b4009842e020a000c0090002001e01c801b0db62c641ba9151006a0194220803900360dd4005801d00a60d5407c8043078e0064016400186ea00e400d8b19006a2c34002800b003a010402986db141600040f58031041a44441688117186a0124003803700ce20cc0158085047e3b8c61e8eae8057023475a40078072001c7598ef51dee0fb42398032800f00e40038f3507da00ea003c02b0eae001c06c877f133a3ce41bc82ba809300e400d82d1022e1b6c7739035006f0eac01540318072006c36d911303be01c413a823f03d20a4c03040098062002400f821f057900c6004801f043e36640084029818a079c0fb804906dd)) (q (ReplayFast.packedGroup 3 0x1f477283a5002a000c0228069104a1ddc823878f072204447ca400988e6021a003c00706ea0062003c03500dd000e00580171fb20024005800300de3b7402287e3008243cc00380008007000c01a80008007002c00680031ea5003600580171fb2204400986f300223c6a002c13f00890006005801b00160004006889d025e0012006c00120320fac0228819121a07e40fd807a8003002c80a800d203a11cc01790b319c63ed400084c5204100360059015003a11ac0109021121a0a3c8698d0f01de13cc0fc820d1b323c6402e816707da003200ec00b202a131402580bf2041001600e80051f69007600590151e32) (q (ReplayFast.packedGroup 2 0x243414781eb0002002c00240018016007c004801500fa001c00080031d8e1b6c76f8045010e2094235890d051e434c077831706de003c6a08ee30c9a3ae2001c00300fa007c0048007000202040c08ede8017007c03e8007001a0002004c015003e01f400380010006002c004800d8db62002005c0070002) (ReplayFast.packedGroup 0 0x9003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34783 : (runProg 6 (evenMask 217) (s34783,get4 s34783 0) p34783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h37 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h98 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34783 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7557,(R u1 Z4 1)⟩,⟨(R u83 Z1023 83),Z4924,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1976 u98 98),Z5482,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2780,(R (R Z6245 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R Z296 u66 66),Z3821,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1333 u10 10),Z5066,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2181 74),(R Z5624 u127 127),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2991,Z6582,Z2991,Z2991⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4152,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5225,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,(R Z5737 u127 127),Z2331,Z2331⟩,⟨Z3158,Z6896,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z715 74),(R Z4617 u127 127),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),Z5370,(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨(R u112 Z2480 112),Z5855,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3378,(R (R Z7308 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z160,Z3645,(R (R Z7659 u21 21) u85 85),Z160⟩,⟨Z1141,Z4980,Z1141,Z1141⟩,⟨(R Z2024 u101 101),(R Z5508 u127 127),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2816,Z6348,Z2816,Z2816⟩⟩,⟨⟨Z336,Z3856,Z336,Z336⟩,⟨(R u83 Z1403 83),Z5097,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2223,(R Z5652 u127 127),Z2223,Z2223⟩,⟨Z3029,Z6698,Z3029,Z3029⟩⟩,⟨⟨(R Z591 u10 10),Z4273,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1573 32),Z5259,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R Z5760 u127 127),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3201,(R (R Z6978 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z761,(R Z4717 u127 127),Z761,Z761⟩,⟨(R u34 Z1820 34),Z5398,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2647,Z5943,Z2647,Z2647⟩,⟨Z3432,Z7379,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3701,(R (R Z7682 u21 21) u85 85),Z194⟩,⟨(R u83 Z1193 83),Z5014,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u112 Z2058 112),Z5567,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2867,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2867,Z2867⟩⟩,⟨⟨Z372,Z3875,Z372,Z372⟩,⟨(R u96 Z1440 96),Z5141,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z5681,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3082,Z6744,Z3082,Z3082⟩⟩,⟨⟨Z638,Z4444,Z638,Z638⟩,⟨(R u32 Z1628 32),Z5288,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z5794,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7064,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4774,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1867 u98 98),Z5435,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2681,Z6008,Z2681,Z2681⟩,⟨Z3465,(R (R Z7432 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z267,Z3763,Z7783,Z267⟩,⟨(R u96 Z1238 96),Z5042,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2112,Z5598,Z2112,Z2112⟩,⟨(R Z2942 u89 89),(R (R Z6477 u21 21) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u74 Z498 74),Z4008,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1487 u21 21),Z5173,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2281 112),Z5714,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,(R (R Z6824 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R Z667 u73 73),Z4556,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1649 96),Z5321,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z5817,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3326,(R Z7119 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u83 Z967 83),Z4863,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5458,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2749,Z6092,Z2749,Z2749⟩,⟨Z3555,(R (R Z7509 u21 21) u85 85),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R (R (R Z7637 u21 21) u85 85) u89 89),(R u65 Z30 65)⟩,⟨Z1031,Z4932,Z1031,Z1031⟩,⟨(R u37 Z1991 37),Z5488,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R Z2785 u114 114),Z6272,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z308,Z3828,Z308,Z308⟩,⟨(R u74 Z1350 74),Z5070,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2201,(R Z5631 u127 127),Z2201,Z2201⟩,⟨(R Z2997 u114 114),Z6636,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z548,Z4168,Z548,Z548⟩,⟨(R u96 Z1546 96),Z5233,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u101 101),Z5743,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3167,(R (R Z6920 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z724,Z4656,Z724,Z724⟩,⟨Z1770,Z5375,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z5864,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3385,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3654,(R (R Z7670 u21 21) u85 85),(R Z164 u3 3)⟩,⟨Z1147,Z4985,Z1147,Z1147⟩,⟨Z2028,Z5518,Z2028,Z2028⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z6357 u89 89),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩⟩,⟨⟨(R Z347 u67 67),Z3861,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1409 u89 89),Z5104,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2230,Z5657,Z2230,Z2230⟩,⟨(R (R Z3047 u115 115) u127 127),Z6710,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z605 74),Z4292,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1578 32),Z5263,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z5768,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,(R Z6983 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z765,(R Z4732 u127 127),Z765,Z765⟩,⟨(R u34 Z1831 34),(R Z5411 u127 127),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5958,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3437,Z7393,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3708,(R (R Z7686 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u32 Z1209 32),(R Z5020 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z5575,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2878,(R (R Z6458 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z380,Z3879,Z380,Z380⟩,⟨(R u96 Z1450 96),Z5146,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R Z5692 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,(R (R Z6781 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R Z644 u9 9),(R Z4468 u127 127),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1632 32),Z5293,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z5800,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7084 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z4809,Z883,Z883⟩,⟨(R u37 Z1873 37),Z5441,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u49 Z2692 49),Z6022,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3496,(R Z7442 u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z275,Z3769,Z7828,Z275⟩,⟨(R u96 Z1245 96),(R Z5050 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u73 73),Z5603,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2965,(R (R Z6484 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4028,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5185,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2292,Z5719,Z2292,Z2292⟩,⟨(R Z3131 u57 57),(R (R Z6828 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z679,Z4573,Z679,Z679⟩,⟨(R u96 Z1653 96),Z5342,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R Z5831 u127 127),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4879,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u37 (R u34 Z1925 34) 37),Z5466,(R u37 (R u34 Z1925 34) 37),(R u37 (R u34 Z1925 34) 37)⟩,⟨(R Z2756 u50 50),(R (R Z6122 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3561,(R Z7515 u89 89),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3632,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1119 u21 21),Z4946,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2002,Z5494,Z2002,Z2002⟩,⟨Z2791,Z6290,Z2791,Z2791⟩⟩,⟨⟨(R Z322 u3 3),Z3832,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1355 u89 89),Z5077,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2208,(R Z5637 u127 127),Z2208,Z2208⟩,⟨Z3006,Z6670,Z3006,Z3006⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4184,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5242,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u101 101),Z5748,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3180,Z6952,Z3180,Z3180⟩⟩,⟨⟨Z738,Z4688,Z738,Z738⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5382,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z5868 u127 127),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3395,(R (R Z7338 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z185,Z3663,(R (R Z7674 u21 21) u85 85),Z185⟩,⟨(R (R Z1169 u19 19) u21 21),Z4996,(R (R Z1169 u19 19) u21 21),(R (R Z1169 u19 19) u21 21)⟩,⟨(R u48 Z2038 48),(R Z5541 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2839 u115 115) u127 127),Z6376,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩⟩,⟨⟨(R Z352 u67 67),Z3866,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5119,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z5665,Z2235,Z2235⟩,⟨Z3052,Z6722,Z3052,Z3052⟩⟩,⟨⟨Z620,Z4344,Z620,Z620⟩,⟨(R u32 Z1582 32),(R Z5267 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z5780,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3226,Z7006,Z3226,Z3226⟩⟩,⟨⟨Z775,Z4742,Z775,Z775⟩,⟨Z1851,Z5422,Z1851,Z1851⟩,⟨Z2673,(R (R Z5981 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3447,Z7410,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,(R Z7714 u89 89),(R u65 Z225 65)⟩,⟨(R u32 Z1216 32),Z5029,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),(R Z5586 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,(R (R Z6467 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z391,Z3883,Z391,Z391⟩,⟨(R u96 Z1457 96),Z5158,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z5700,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,Z6797,Z3104,Z3104⟩⟩,⟨⟨Z652,(R Z4509 u127 127),Z652,Z652⟩,⟨(R u32 Z1638 32),Z5303,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),Z5809,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3318,(R (R Z7109 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z906 u50 50),Z4833,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 Z1880 37),Z5445,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u113 Z2712 113),Z6040,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3515,Z7479,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z282,Z3793,Z282,Z282⟩,⟨(R (R Z1279 u9 9) u57 57),Z5058,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2142,Z5612,Z2142,Z2142⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6489 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z512,(R Z4048 u127 127),Z512,Z512⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5192 u127 127),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u37 Z2310 37),Z5723,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3150,Z6853,Z3150,Z3150⟩⟩,⟨⟨(R Z697 u10 10),Z4584,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1657 96),Z5353,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),(R Z5837 u127 127),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3351,Z7159,Z3351,Z3351⟩⟩,⟨⟨(R Z1014 u19 19),(R Z4903 u127 127),(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u34 Z1943 34),(R Z5472 u127 127),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2763,Z6134,Z2763,Z2763⟩,⟨Z3572,Z7538,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3639,(R (R Z7655 u21 21) u85 85),Z141⟩,⟨Z1137,Z4964,Z1137,Z1137⟩,⟨Z2020,(R Z5502 u127 127),Z2020,Z2020⟩,⟨Z2807,Z6324,Z2807,Z2807⟩⟩,⟨⟨Z328,Z3850,Z328,Z328⟩,⟨(R Z1382 u19 19),(R Z5087 u127 127),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2212,Z5644,Z2212,Z2212⟩,⟨(R (R Z3021 u51 51) u57 57),Z6684,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4216,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1560 96),Z5253,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R Z5752 u127 127),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,(R (R Z6973 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z742,(R Z4708 u127 127),Z742,Z742⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5389 u127 127),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z5879,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3424,(R (R Z7342 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3670,(R (R Z7678 u21 21) u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨(R u83 Z1180 83),Z5006,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2045 48),Z5555,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2862,Z6390,Z2862,Z2862⟩⟩,⟨⟨Z357,Z3871,Z357,Z357⟩,⟨(R u32 Z1426 32),(R Z5137 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2239,(R Z5671 u127 127),Z2239,Z2239⟩,⟨Z3077,(R (R Z6736 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z628,Z4405,Z628,Z628⟩,⟨(R u96 Z1603 96),Z5281,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z5786,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3234,Z7024,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4757,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1863,(R Z5430 u127 127),Z1863,Z1863⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z5986 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3455,(R (R Z7428 u21 21) u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z259,Z3759,(R Z7729 u89 89),Z259⟩,⟨(R u96 Z1229 96),Z5036,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5590,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),(R (R Z6472 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z403,Z3926,Z403,Z403⟩,⟨Z1476,(R Z5164 u127 127),Z1476,Z1476⟩,⟨(R u112 Z2274 112),(R Z5707 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z659,Z4532,Z659,Z659⟩,⟨(R u96 Z1645 96),(R Z5309 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z5813 u127 127),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3322,(R (R Z7114 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4851,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u37 Z1887 37),Z5454,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2742,(R (R Z6055 u21 21) u85 85),Z2742,Z2742⟩,⟨Z3536,(R (R Z7505 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z289,Z3799,Z289,Z289⟩,⟨Z1316,Z5062,Z1316,Z1316⟩,⟨Z2168,Z5618,Z2168,Z2168⟩,⟨Z2982,(R Z6525 u89 89),Z2982,Z2982⟩⟩,⟨⟨Z531,Z4136,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5213,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2315 37),(R Z5731 u127 127),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R Z3154 u127 127),Z6873,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z705,Z4604,Z705,Z705⟩,⟨(R u34 Z1723 34),Z5364,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2476 112),Z5845,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3359,Z7168,Z3359,Z3359⟩⟩,⟨⟨(R u83 Z1018 83),Z4916,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R Z1972 u98 98) u101 101),Z5476,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨Z2770,Z6154,Z2770,Z2770⟩,⟨Z3579,Z7550,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7563,(R u1 Z6 1)⟩,⟨(R u83 Z1024 83),Z4926,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1977,Z5483,Z1977,Z1977⟩,⟨(R Z2781 u114 114),(R (R Z6246 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z3823,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1347 74),Z5067,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2183 u98 98),Z5626,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2993 u114 114),Z6584,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4156,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5227,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,Z5738,Z2333,Z2333⟩,⟨Z3163,Z6898,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z716 74),(R Z4620 u127 127),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),Z5371,(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,⟨(R u112 Z2481 112),(R Z5856 u127 127),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3380,Z7314,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z161,Z3647,(R (R Z7667 u21 21) u85 85),Z161⟩,⟨(R Z1142 u85 85),Z4981,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2025 u101 101),Z5514,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2817,(R (R Z6353 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z341,Z3857,Z341,Z341⟩,⟨(R u83 Z1404 83),Z5098,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2224,Z5653,Z2224,Z2224⟩,⟨Z3035,Z6701,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z593 74),Z4276,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1574 32),Z5260,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z5761,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3202,(R (R Z6979 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z762,(R Z4720 u127 127),Z762,Z762⟩,⟨(R u34 Z1821 34),(R Z5402 u127 127),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2648,Z5951,Z2648,Z2648⟩,⟨Z3433,Z7384,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3703,(R (R Z7683 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R Z1198 u85 85),Z5015,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2061 112),Z5569,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2869,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2869,Z2869⟩⟩,⟨⟨Z377,Z3876,Z377,Z377⟩,⟨(R u96 Z1444 96),Z5143,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z5685,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3086,Z6746,Z3086,Z3086⟩⟩,⟨⟨(R Z639 u9 9),Z4448,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1629 32),Z5290,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z5795 u127 127),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7070 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4779,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1868 u98 98),Z5436,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2682 49),Z6012,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3488,(R (R Z7433 u21 21) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z269,Z3764,Z7795,Z269⟩,⟨(R u96 Z1241 96),Z5045,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2131 u73 73),Z5599,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2946,(R (R Z6478 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z501 74),Z4009,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1490 u21 21),Z5181,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2285 112),Z5715,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3125,(R (R Z6825 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨(R Z669 u73 73),Z4557,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1650 96),Z5322,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R Z5822 u127 127),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3327,(R Z7124 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4871,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5459,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2750,Z6096,Z2750,Z2750⟩,⟨Z3557,(R (R Z7510 u21 21) u85 85),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3618,(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1041,Z4934,Z1041,Z1041⟩,⟨(R u37 Z1993 37),Z5489,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R Z2786 u114 114),Z6276,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z309,Z3829,Z309,Z309⟩,⟨Z1351,Z5071,Z1351,Z1351⟩,⟨Z2203,Z5632,Z2203,Z2203⟩,⟨(R Z2998 u114 114),Z6650,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z557,Z4172,Z557,Z557⟩,⟨(R u96 Z1547 96),Z5235,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2343 u101 101),Z5744,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3175,(R (R Z6934 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z735,Z4664,Z735,Z735⟩,⟨(R (R Z1786 u33 33) u51 51),Z5376,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z5865 u127 127),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3392,(R (R Z7334 u21 21) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3656,(R (R Z7671 u21 21) u85 85),(R Z165 u3 3)⟩,⟨Z1148,Z4989,Z1148,Z1148⟩,⟨(R Z2029 u101 101),(R Z5531 u127 127),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z6359 u89 89),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩⟩,⟨⟨(R Z348 u67 67),Z3862,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,Z5110,Z1413,Z1413⟩,⟨Z2231,Z5658,Z2231,Z2231⟩,⟨(R Z3049 u115 115),Z6713,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z606 74),Z4329,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1579 32),Z5264,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),(R Z5773 u127 127),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,(R Z6986 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z772,Z4733,Z772,Z772⟩,⟨(R u34 Z1834 34),(R Z5414 u127 127),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2652 u50 50) u51 51),Z5966,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3439,Z7395,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3710,(R (R Z7687 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u32 Z1210 32),Z5024,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z5579,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2887,(R (R Z6460 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,⟨(R u96 Z1451 96),(R Z5147 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z5693,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,Z6792,Z3100,Z3100⟩⟩,⟨⟨Z646,Z4496,Z646,Z646⟩,⟨(R u32 Z1633 32),(R Z5297 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R Z5801 u127 127),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7088,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z4811,Z894,Z894⟩,⟨(R u37 Z1874 37),(R Z5442 u127 127),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u49 (R u37 Z2693 37) 49),Z6024,(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3510,(R Z7443 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z276,Z3771,Z7830,Z276⟩,⟨(R u96 Z1247 96),(R Z5053 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z5606,Z2136,Z2136⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6485 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4033,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5186 u127 127),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2295,Z5720,Z2295,Z2295⟩,⟨Z3137,(R Z6830 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z680,Z4576,Z680,Z680⟩,⟨(R u96 Z1654 96),Z5343,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),Z5832,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3335,Z7152,Z3335,Z3335⟩⟩,⟨⟨Z989,Z4883,Z989,Z989⟩,⟨(R u37 (R u34 Z1930 34) 37),Z5467,(R u37 (R u34 Z1930 34) 37),(R u37 (R u34 Z1930 34) 37)⟩,⟨(R Z2757 u50 50),(R (R Z6123 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3564,(R Z7518 u89 89),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3633,(R (R (R Z7642 u21 21) u85 85) u89 89),(R u1 Z41 1)⟩,⟨Z1121,(R Z4951 u127 127),Z1121,Z1121⟩,⟨Z2009,Z5497,Z2009,Z2009⟩,⟨Z2795,(R (R Z6301 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R Z323 u3 3),Z3842,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1360,Z5079,Z1360,Z1360⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z3009,Z6672,Z3009,Z3009⟩⟩,⟨⟨(R Z563 u67 67),(R Z4188 u127 127),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1557 96),Z5247,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u101 101),(R Z5749 u127 127),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3181,Z6954,Z3181,Z3181⟩⟩,⟨⟨Z739,(R Z4692 u127 127),Z739,Z739⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5383,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2515 113),(R Z5870 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3397,(R (R Z7339 u21 21) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z186,Z3665,(R (R Z7675 u21 21) u85 85),Z186⟩,⟨(R (R Z1170 u19 19) u21 21),Z4997,(R (R Z1170 u19 19) u21 21),(R (R Z1170 u19 19) u21 21)⟩,⟨(R u48 Z2039 48),Z5543,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z6380,Z2840,Z2840⟩⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5122,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z5666,Z2236,Z2236⟩,⟨Z3054,Z6725,Z3054,Z3054⟩⟩,⟨⟨Z621,Z4348,Z621,Z621⟩,⟨(R u96 Z1599 96),Z5269,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z5781,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3228,Z7008,Z3228,Z3228⟩⟩,⟨⟨Z777,Z4745,Z777,Z777⟩,⟨Z1852,Z5423,Z1852,Z1852⟩,⟨Z2674,(R (R Z5982 u21 21) u85 85),Z2674,Z2674⟩,⟨Z3449,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3735,(R Z7716 u89 89),(R u65 Z231 65)⟩,⟨(R u32 Z1218 32),Z5030,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z5587,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2892,(R (R Z6468 u21 21) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z392,Z3884,Z392,Z392⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z5701 u127 127),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,Z6799,Z3105,Z3105⟩⟩,⟨⟨Z653,(R Z4512 u127 127),Z653,Z653⟩,⟨(R u32 Z1642 32),Z5304,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R Z5810 u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3319,(R (R Z7111 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z907 u50 50),Z4843,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 Z1881 37),Z5446,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u113 Z2718 113),Z6046,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3528,Z7483,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z283,Z3794,Z283,Z283⟩,⟨(R (R Z1280 u9 9) u57 57),Z5059,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u34 Z2144 34),Z5615,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2973,(R (R Z6492 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨Z518,Z4056,Z518,Z518⟩,⟨Z1519,Z5197,Z1519,Z1519⟩,⟨(R u37 Z2312 37),(R Z5724 u127 127),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3151,Z6855,Z3151,Z3151⟩⟩,⟨⟨(R u74 Z702 74),(R Z4585 u127 127),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1658 96),Z5357,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z5838,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩,⟨⟨Z1015,Z4904,Z1015,Z1015⟩,⟨Z1966,Z5473,Z1966,Z1966⟩,⟨Z2764,Z6146,Z2764,Z2764⟩,⟨Z3574,Z7546,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3641,(R (R Z7656 u21 21) u85 85),Z152⟩,⟨Z1138,Z4973,Z1138,Z1138⟩,⟨Z2021,Z5504,Z2021,Z2021⟩,⟨(R Z2809 u51 51),Z6328,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z330,Z3852,Z330,Z330⟩,⟨(R Z1385 u19 19),Z5089,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2214,Z5645,Z2214,Z2214⟩,⟨(R (R Z3023 u51 51) u57 57),Z6686,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z587 u10 10),Z4221,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1561 96),Z5256,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z5757,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,(R (R Z6975 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨Z743,Z4709,Z743,Z743⟩,⟨(R (R Z1815 u67 67) u115 115),Z5392,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2628,Z5930,Z2628,Z2628⟩,⟨Z3425,(R Z7351 u89 89),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3680,(R (R Z7679 u21 21) u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨(R u83 Z1181 83),Z5007,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u48 Z2047 48),(R Z5558 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2864,Z6393,Z2864,Z2864⟩⟩,⟨⟨Z359,Z3872,Z359,Z359⟩,⟨(R u32 Z1430 32),Z5138,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,Z5678,Z2240,Z2240⟩,⟨Z3078,Z6739,Z3078,Z3078⟩⟩,⟨⟨Z632,Z4416,Z632,Z632⟩,⟨(R u96 Z1604 96),Z5283,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z5787 u127 127),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3235,Z7054,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4763,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1864,Z5432,Z1864,Z1864⟩,⟨(R (R Z2678 u114 114) u115 115),Z5994,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3456,(R (R Z7429 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z261,Z3760,(R Z7730 u89 89),Z261⟩,⟨(R u96 Z1232 96),Z5037,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5592,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),(R (R Z6473 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z404,Z3980,Z404,Z404⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨(R u112 Z2275 112),Z5711,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3113,(R (R Z6820 u21 21) u85 85),Z3113,Z3113⟩⟩,⟨⟨Z660,Z4536,Z660,Z660⟩,⟨(R u96 Z1646 96),(R Z5312 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z5814,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3323,(R (R Z7115 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4854,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1891 37),Z5455,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2743,(R (R Z6056 u21 21) u85 85),Z2743,Z2743⟩,⟨Z3540,(R (R Z7506 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z293,Z3810,Z293,Z293⟩,⟨Z1325,Z5063,Z1325,Z1325⟩,⟨(R u74 Z2169 74),Z5619,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2984,(R Z6526 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4140,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5217,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,Z5732,Z2318,Z2318⟩,⟨(R Z3155 u127 127),Z6876,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z706,Z4605,Z706,Z706⟩,⟨(R u34 Z1725 34),Z5365,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2477 112),(R Z5846 u127 127),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3372,Z7169,Z3372,Z3372⟩⟩,⟨⟨(R u83 Z1019 83),Z4918,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R (R Z1973 u98 98) u101 101),Z5477,(R (R Z1973 u98 98) u101 101),(R (R Z1973 u98 98) u101 101)⟩,⟨Z2774,Z6156,Z2774,Z2774⟩,⟨Z3589,Z7551,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R (R (R Z7634 u21 21) u85 85) u89 89),(R u1 Z13 1)⟩,⟨(R u83 Z1025 83),Z4930,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u37 Z1989 37),Z5484,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2782 u114 114),(R (R Z6248 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z299 u66 66),Z3826,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1348,Z5068,Z1348,Z1348⟩,⟨Z2189,Z5627,Z2189,Z2189⟩,⟨(R Z2994 u114 114),Z6589,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z544,Z4160,Z544,Z544⟩,⟨(R u32 Z1534 32),Z5228,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,Z5741,Z2337,Z2337⟩,⟨Z3164,Z6899,Z3164,Z3164⟩⟩,⟨⟨Z717,Z4633,Z717,Z717⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),(R Z5372 u127 127),(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨(R u112 Z2482 112),(R Z5859 u127 127),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3382,Z7316,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3649,(R (R Z7668 u21 21) u85 85),(R Z162 u3 3)⟩,⟨(R Z1143 u85 85),Z4982,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2026 u101 101),Z5515,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2823,(R (R Z6354 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z342,Z3859,Z342,Z342⟩,⟨Z1405,Z5100,Z1405,Z1405⟩,⟨Z2226,Z5654,Z2226,Z2226⟩,⟨Z3041,Z6704,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z594 74),Z4280,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1575 32),Z5261,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z5764,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3204,(R (R Z6980 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z763,Z4721,Z763,Z763⟩,⟨(R u34 Z1822 34),Z5403,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2649 u50 50) u51 51),Z5954,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3434,Z7388,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3704,(R (R Z7684 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1201,Z5016,Z1201,Z1201⟩,⟨(R u112 Z2064 112),Z5570,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2870,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2870,Z2870⟩⟩,⟨⟨Z378,Z3877,Z378,Z378⟩,⟨(R u96 Z1445 96),Z5144,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),(R Z5686 u127 127),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3092,Z6747,Z3092,Z3092⟩⟩,⟨⟨(R Z640 u9 9),Z4452,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1630 32),(R Z5291 u127 127),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),Z5796,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7077,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,Z5437,Z1869,Z1869⟩,⟨(R u49 Z2686 49),Z6014,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3493,(R Z7438 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z270,Z3765,Z7823,Z270⟩,⟨(R u96 Z1242 96),(R Z5046 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2133 u73 73),Z5600,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2958,(R (R Z6480 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z504 74),Z4012,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1502,Z5183,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R Z5716 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3126 u57 57),(R (R Z6826 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z670 u73 73),Z4560,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1651 96),Z5331,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z5826,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3328,Z7138,Z3328,Z3328⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z4875 u127 127),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5462,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2754,Z6098,Z2754,Z2754⟩,⟨Z3559,(R (R Z7511 u21 21) u85 85),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3619,(R (R (R Z7639 u21 21) u85 85) u89 89),(R u1 Z36 1)⟩,⟨Z1095,Z4935,Z1095,Z1095⟩,⟨Z1996,Z5492,Z1996,Z1996⟩,⟨Z2787,Z6284,Z2787,Z2787⟩⟩,⟨⟨Z310,Z3830,Z310,Z310⟩,⟨(R u74 Z1352 74),(R Z5072 u127 127),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2204,Z5633,Z2204,Z2204⟩,⟨Z2999,Z6656,Z2999,Z2999⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4173,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5236,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2344,Z5745,Z2344,Z2344⟩,⟨Z3176,Z6945,Z3176,Z3176⟩⟩,⟨⟨Z736,Z4668,Z736,Z736⟩,⟨(R (R Z1787 u3 3) u33 33),Z5377,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),Z5866,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3393,(R (R Z7336 u21 21) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z167,Z3658,(R (R Z7672 u21 21) u85 85),Z167⟩,⟨Z1158,(R Z4990 u127 127),Z1158,Z1158⟩,⟨(R u48 Z2032 48),Z5537,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2836 u115 115),(R Z6360 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3863,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5116,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,Z5661,Z2233,Z2233⟩,⟨(R (R Z3050 u115 115) u127 127),Z6717,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z616,Z4332,Z616,Z616⟩,⟨(R u32 Z1580 32),Z5265,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z5777,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3210,Z7002,Z3210,Z3210⟩⟩,⟨⟨Z773,Z4734,Z773,Z773⟩,⟨Z1843,(R Z5417 u127 127),Z1843,Z1843⟩,⟨Z2671,Z5968,Z2671,Z2671⟩,⟨Z3445,(R (R Z7399 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3715,(R Z7699 u89 89),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u32 Z1212 32),Z5027,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z5582,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2888,(R (R Z6465 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨(R u96 Z1452 96),Z5152,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z5696,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,(R (R Z6794 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z647,Z4497,Z647,Z647⟩,⟨(R u32 Z1634 32),Z5298,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),Z5805,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7090,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z904,(R Z4812 u127 127),Z904,Z904⟩,⟨(R u37 Z1875 37),Z5443,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6026,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3512,Z7454,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z277,Z3773,Z7846,Z277⟩,⟨Z1255,(R Z5056 u127 127),Z1255,Z1255⟩,⟨(R u34 Z2138 34),Z5608,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6486 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4041,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z1516 u85 85),(R Z5189 u127 127),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2302,Z5721,Z2302,Z2302⟩,⟨Z3138,Z6851,Z3138,Z3138⟩⟩,⟨⟨(R Z694 u10 10),Z4577,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1655 96),Z5347,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z5833,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3337,Z7154,Z3337,Z3337⟩⟩,⟨⟨Z1005,Z4892,Z1005,Z1005⟩,⟨(R u37 (R u34 Z1931 34) 37),Z5468,(R u37 (R u34 Z1931 34) 37),(R u37 (R u34 Z1931 34) 37)⟩,⟨(R Z2759 u50 50),(R (R Z6124 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3566,(R Z7519 u89 89),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3635,(R (R Z7653 u21 21) u85 85),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1133,Z4959,Z1133,Z1133⟩,⟨Z2010,Z5499,Z2010,Z2010⟩,⟨Z2796,(R (R Z6302 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z325 u3 3),Z3847,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1376,Z5080,Z1376,Z1376⟩,⟨Z2210,Z5641,Z2210,Z2210⟩,⟨Z3018,Z6676,Z3018,Z3018⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4197,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z5251,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z5750,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3182,Z6956,Z3182,Z3182⟩⟩,⟨⟨Z740,Z4701,Z740,Z740⟩,⟨Z1796,Z5384,Z1796,Z1796⟩,⟨(R u113 Z2516 113),(R Z5871 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3399,(R (R Z7340 u21 21) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z187,Z3666,(R (R Z7676 u21 21) u85 85),Z187⟩,⟨(R (R Z1171 u19 19) u21 21),Z5000,(R (R Z1171 u19 19) u21 21),(R (R Z1171 u19 19) u21 21)⟩,⟨(R u48 Z2041 48),Z5547,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2841,Z6384,Z2841,Z2841⟩⟩,⟨⟨Z354,Z3869,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5127,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2237,Z5667,Z2237,Z2237⟩,⟨Z3067,Z6728,Z3067,Z3067⟩⟩,⟨⟨Z622,Z4381,Z622,Z622⟩,⟨(R u96 Z1600 96),Z5272,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),(R Z5782 u127 127),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3232,Z7016,Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4751,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,Z5427,Z1853,Z1853⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z5983 u21 21) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3452,(R (R Z7425 u21 21) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3756,(R Z7723 u89 89),(R (R Z244 u85 85) u101 101)⟩,⟨(R u32 Z1219 32),Z5034,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R Z6469 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z400,Z3885,Z400,Z400⟩,⟨Z1466,Z5161,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z5704 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3107,Z6803,Z3107,Z3107⟩⟩,⟨⟨Z654,Z4516,Z654,Z654⟩,⟨(R u96 Z1643 96),Z5305,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z5811,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3320,(R (R Z7112 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z908 u50 50),(R Z4848 u127 127),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 Z1885 37),Z5447,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2731 u85 85) u101 101),(R (R Z6053 u21 21) u85 85),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3531,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z287,Z3795,Z287,Z287⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨(R Z2159 u10 10),(R Z5616 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2975,(R Z6512 u89 89),Z2975,Z2975⟩⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5203,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2313 37),Z5727,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R Z3152 u127 127),Z6863,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4588 u127 127),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5362 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),Z5841,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3353,Z7162,Z3353,Z3353⟩⟩,⟨⟨(R u83 Z1016 83),Z4908,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1970,Z5474,Z1970,Z1970⟩,⟨Z2768,Z6148,Z2768,Z2768⟩,⟨Z3575,Z7547,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3642,(R (R Z7657 u21 21) u85 85),Z158⟩,⟨Z1139,Z4974,Z1139,Z1139⟩,⟨Z2022,(R Z5505 u127 127),Z2022,Z2022⟩,⟨(R Z2810 u51 51),Z6332,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u83 Z1394 83),Z5091,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2217,(R Z5646 u127 127),Z2217,Z2217⟩,⟨(R (R Z3025 u51 51) u57 57),Z6688,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4236,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1570,(R Z5257 u127 127),Z1570,Z1570⟩,⟨(R u48 Z2359 48),Z5758,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3191,(R (R Z6976 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z746,Z4713,Z746,Z746⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5396 u127 127),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2645,Z5934,Z2645,Z2645⟩,⟨Z3427,Z7367,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3697,(R (R Z7680 u21 21) u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨(R u83 Z1191 83),Z5010,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2048 48),Z5562,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2865,Z6396,Z2865,Z2865⟩⟩,⟨⟨Z360,Z3873,Z360,Z360⟩,⟨(R u32 Z1431 32),Z5139,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2241,(R Z5679 u127 127),Z2241,Z2241⟩,⟨Z3080,Z6741,Z3080,Z3080⟩⟩,⟨⟨Z633,Z4432,Z633,Z633⟩,⟨(R u96 Z1606 96),(R Z5284 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R Z5788 u127 127),Z2401,Z2401⟩,⟨Z3236,(R (R Z7056 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4767 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1865 u98 98),Z5433,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2679 u115 115),Z5996,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3460,(R (R Z7430 u21 21) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3761,Z7780,Z262⟩,⟨(R u96 Z1235 96),Z5040,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5596,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R (R Z6474 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z405,Z3981,Z405,Z405⟩,⟨Z1479,(R Z5171 u127 127),Z1479,Z1479⟩,⟨(R u112 Z2279 112),Z5712,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,(R (R Z6822 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z665 u73 73),Z4548,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1647 96),Z5318,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R Z5815 u127 127),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3324,(R (R Z7116 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4860,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5456,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2744,Z6080,Z2744,Z2744⟩,⟨Z3543,(R (R Z7507 u21 21) u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3813,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1328 u10 10),Z5064,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2172 74),Z5620,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2985,Z6578,Z2985,Z2985⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4144,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5220,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,Z5733,Z2327,Z2327⟩,⟨Z3156,(R (R Z6889 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z707,Z4613,Z707,Z707⟩,⟨(R u34 Z1730 34),Z5368,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2478 112),(R Z5849 u127 127),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3373,(R (R Z7295 u21 21) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u83 Z1021 83),Z4919,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R Z1974 u101 101),(R Z5480 u127 127),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2775,Z6160,Z2775,Z2775⟩,⟨Z3591,Z7555,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3616,(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1027,Z4931,Z1027,Z1027⟩,⟨(R u37 Z1990 37),(R Z5487 u127 127),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z2783 u114 114),(R Z6252 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R u74 Z1349 74),Z5069,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2191,Z5630,Z2191,Z2191⟩,⟨(R Z2996 u114 114),Z6632,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z545,Z4164,Z545,Z545⟩,⟨(R u32 Z1535 32),Z5230,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2340,(R Z5742 u127 127),Z2340,Z2340⟩,⟨Z3166,Z6900,Z3166,Z3166⟩⟩,⟨⟨Z721,Z4652,Z721,Z721⟩,⟨Z1765,Z5373,Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z5862 u127 127),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3384,Z7318,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3651,(R (R Z7669 u21 21) u85 85),(R Z163 u3 3)⟩,⟨(R Z1145 u85 85),Z4984,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2027 u101 101),Z5516,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2829,(R (R Z6356 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z346,Z3860,Z346,Z346⟩,⟨(R u83 Z1406 83),(R Z5101 u127 127),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2229,Z5656,Z2229,Z2229⟩,⟨(R (R Z3046 u115 115) u127 127),Z6708,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z600,Z4288,Z600,Z600⟩,⟨(R u32 Z1576 32),Z5262,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),(R Z5767 u127 127),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3206,(R (R Z6981 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z764,(R Z4725 u127 127),Z764,Z764⟩,⟨Z1828,Z5410,Z1828,Z1828⟩,⟨(R (R Z2650 u50 50) u51 51),Z5956,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3436,Z7392,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3706,(R (R Z7685 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1203 32),Z5019,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),(R Z5571 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2872,(R (R Z6457 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z379,Z3878,Z379,Z379⟩,⟨(R u96 Z1446 96),Z5145,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),Z5687,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3093,(R (R Z6767 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R Z643 u9 9),Z4464,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1631 32),Z5292,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),Z5797,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7083 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4802,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1870 u98 98),Z5438,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 (R u37 Z2687 37) 49),Z6018,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,⟨Z3495,(R Z7439 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z272,Z3767,Z7827,Z272⟩,⟨(R u96 Z1244 96),Z5049,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u73 73),Z5602,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2959,(R (R Z6481 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4017,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨(R u112 Z2287 112),Z5717,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3130 u57 57),(R (R Z6827 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z671,Z4568,Z671,Z671⟩,⟨(R u96 Z1652 96),Z5335,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z5830,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3331,Z7139,Z3331,Z3331⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4878,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R Z2755 u50 50),(R (R Z6121 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3560,(R Z7513 u89 89),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3620,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u1 Z38 1)⟩,⟨Z1114,Z4940,Z1114,Z1114⟩,⟨Z1997,(R Z5493 u127 127),Z1997,Z1997⟩,⟨Z2789,Z6288,Z2789,Z2789⟩⟩,⟨⟨Z320,Z3831,Z320,Z320⟩,⟨(R u74 Z1353 74),Z5073,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2205,Z5636,Z2205,Z2205⟩,⟨Z3005,Z6664,Z3005,Z3005⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4176,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),Z5241,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2345 u101 101),(R Z5746 u127 127),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3179,(R (R Z6947 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z737,Z4677,Z737,Z737⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5381 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2501 49),(R Z5867 u127 127),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3394,(R (R Z7337 u21 21) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z184,Z3661,(R (R Z7673 u21 21) u85 85),Z184⟩,⟨Z1168,Z4995,Z1168,Z1168⟩,⟨(R u48 Z2035 48),Z5540,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2838 u115 115) u127 127),Z6373,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨(R Z351 u67 67),Z3864,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),Z5118,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2234,(R Z5662 u127 127),Z2234,Z2234⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z6719 u21 21) u85 85),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z618,Z4336,Z618,Z618⟩,⟨(R u32 Z1581 32),Z5266,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),(R Z5778 u127 127),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3222,Z7003,Z3222,Z3222⟩⟩,⟨⟨Z774,Z4738,Z774,Z774⟩,⟨Z1850,Z5420,Z1850,Z1850⟩,⟨Z2672,Z5976,Z2672,Z2672⟩,⟨Z3446,Z7404,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3716,(R Z7701 u89 89),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),(R Z5028 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R Z5583 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2890,(R (R Z6466 u21 21) u85 85),Z2890,Z2890⟩⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,⟨(R u96 Z1456 96),Z5157,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z5697 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,(R Z6795 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z648,Z4508,Z648,Z648⟩,⟨(R u32 Z1636 32),Z5301,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z5807,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3317,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z905 u50 50),Z4816,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u37 Z1879 37),Z5444,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u113 Z2708 113),Z6030,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3514,Z7460,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z281,Z3774,Z281,Z281⟩,⟨(R (R Z1278 u9 9) u57 57),Z5057,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u34 Z2141 34),Z5611,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6488 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4044,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5191 u127 127),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2305,Z5722,Z2305,Z2305⟩,⟨Z3139,Z6852,Z3139,Z3139⟩⟩,⟨⟨Z695,Z4580,Z695,Z695⟩,⟨(R u96 Z1656 96),Z5352,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R Z5834 u127 127),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3339,Z7156,Z3339,Z3339⟩⟩,⟨⟨(R Z1010 u19 19),(R Z4900 u127 127),(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u37 Z1934 37),Z5471,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2762,(R Z6126 u89 89),Z2762,Z2762⟩,⟨Z3569,Z7535,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3637,(R (R Z7654 u21 21) u85 85),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1134,Z4960,Z1134,Z1134⟩,⟨Z2013,Z5501,Z2013,Z2013⟩,⟨Z2797,(R (R Z6304 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z326 u3 3),Z3848,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1381 u19 19),Z5083,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2211,(R Z5642 u127 127),Z2211,Z2211⟩,⟨(R (R Z3020 u51 51) u57 57),Z6680,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5252,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),(R Z5751 u127 127),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3184,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z741,Z4704,Z741,Z741⟩,⟨(R Z1812 u115 115),Z5385,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2518 113),(R Z5872 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3422,(R (R Z7341 u21 21) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3668,(R (R Z7677 u21 21) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1173 u19 19),(R Z5001 u127 127),(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u48 Z2044 48),(R Z5550 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2847,Z6388,Z2847,Z2847⟩⟩,⟨⟨Z356,Z3870,Z356,Z356⟩,⟨(R u32 Z1425 32),Z5133,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,Z5670,Z2238,Z2238⟩,⟨Z3075,Z6732,Z3075,Z3075⟩⟩,⟨⟨Z627,Z4389,Z627,Z627⟩,⟨(R u96 Z1601 96),Z5280,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R Z5785 u127 127),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3233,Z7017,Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4753,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1854,Z5429,Z1854,Z1854⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z5984 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3454,(R (R Z7427 u21 21) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z247,Z3758,(R Z7727 u89 89),Z247⟩,⟨(R u32 Z1221 32),(R Z5035 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z5589,Z2084,Z2084⟩,⟨(R u113 Z2924 113),(R (R Z6470 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z401,Z3886,Z401,Z401⟩,⟨Z1472,Z5163,Z1472,Z1472⟩,⟨(R u112 Z2273 112),(R Z5706 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,Z6804,Z3108,Z3108⟩⟩,⟨⟨Z658,Z4520,Z658,Z658⟩,⟨(R u96 Z1644 96),(R Z5306 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z5812,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3321,(R (R Z7113 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z920,Z4850,Z920,Z920⟩,⟨(R u37 Z1886 37),(R Z5453 u127 127),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2734,(R (R Z6054 u21 21) u85 85),Z2734,Z2734⟩,⟨Z3533,(R (R Z7503 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z288,Z3797,Z288,Z288⟩,⟨Z1312,Z5061,Z1312,Z1312⟩,⟨(R u74 Z2166 74),Z5617,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2979,(R Z6516 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z522,Z4124,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5211,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z5730,Z2314,Z2314⟩,⟨(R Z3153 u127 127),Z6871,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4600,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5363,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R Z5842 u127 127),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3357,Z7163,Z3357,Z3357⟩⟩,⟨⟨(R u83 Z1017 83),Z4910,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R Z1971 u98 98) u101 101),Z5475,(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩,⟨Z2769,Z6152,Z2769,Z2769⟩,⟨Z3578,Z7548,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3644,(R (R Z7658 u21 21) u85 85),Z159⟩,⟨Z1140,Z4979,Z1140,Z1140⟩,⟨Z2023,Z5506,Z2023,Z2023⟩,⟨(R Z2813 u51 51),Z6340,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z335,Z3855,Z335,Z335⟩,⟨(R u83 Z1395 83),Z5093,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2219,(R Z5649 u127 127),Z2219,Z2219⟩,⟨Z3028,Z6692,Z3028,Z3028⟩⟩,⟨⟨Z590,Z4237,Z590,Z590⟩,⟨Z1572,Z5258,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z5759,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3193,(R (R Z6977 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z749,Z4716,Z749,Z749⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨Z2646,Z5942,Z2646,Z2646⟩,⟨Z3430,Z7369,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3699,(R (R Z7681 u21 21) u85 85),(R Z192 u67 67)⟩,⟨(R u83 Z1192 83),(R Z5011 u127 127),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2050 48),Z5566,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2866,Z2866⟩⟩,⟨⟨Z365,Z3874,Z365,Z365⟩,⟨(R u32 Z1432 32),Z5140,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,Z5680,Z2242,Z2242⟩,⟨Z3081,Z6742,Z3081,Z3081⟩⟩,⟨⟨Z634,Z4436,Z634,Z634⟩,⟨(R u32 Z1627 32),Z5287,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z5792,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,Z7062,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4773,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1866 u98 98),Z5434,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2680 u114 114),Z6006,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3462,(R (R Z7431 u21 21) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3762,Z7781,Z263⟩,⟨(R u96 Z1236 96),(R Z5041 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,(R Z5597 u127 127),Z2110,Z2110⟩,⟨(R u113 Z2936 113),(R (R Z6476 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3993,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1485,Z5172,Z1485,Z1485⟩,⟨(R u112 Z2280 112),Z5713,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3120,(R (R Z6823 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R Z666 u73 73),Z4553,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1648 96),Z5319,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R Z5816 u127 127),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3325,(R (R Z7117 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4861,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5457,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2748,Z6084,Z2748,Z2748⟩,⟨Z3553,(R (R Z7508 u21 21) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3817,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1330 u10 10),Z5065,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2178 74),Z5623,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2988,Z6580,Z2988,Z2988⟩⟩,⟨⟨(R Z535 u9 9),Z4148,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1531 32),Z5224,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z5736,Z2328,Z2328⟩,⟨(R Z3157 u127 127),Z6894,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u74 Z714 74),Z4616,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5369,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2479 112),(R Z5852 u127 127),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3375,Z7306,Z3375,Z3375⟩⟩,⟨⟨(R u83 Z1022 83),Z4922,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R (R Z1975 u98 98) u101 101),Z5481,(R (R Z1975 u98 98) u101 101),(R (R Z1975 u98 98) u101 101)⟩,⟨Z2776,Z6240,Z2776,Z2776⟩,⟨Z3594,Z7556,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34783 ok34783)
