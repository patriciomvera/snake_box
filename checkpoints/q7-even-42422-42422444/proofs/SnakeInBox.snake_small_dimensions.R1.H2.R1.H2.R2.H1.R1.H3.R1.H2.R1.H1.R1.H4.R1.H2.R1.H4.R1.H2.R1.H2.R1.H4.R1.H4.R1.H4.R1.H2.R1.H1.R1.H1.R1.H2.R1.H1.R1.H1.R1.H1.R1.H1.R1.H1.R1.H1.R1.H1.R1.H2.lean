import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s41628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 9076870056433054236754) (lf 90117)) (node (lf 34638307680279) (lf 783718697226534928) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406084) (lf 74769341120520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727731871803) (lf 10335059994) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 13892706443) (lf 13892706443)) (node (lf 8389107741) (lf 9371900852629469298742) (lf 8389107741) (lf 8389107741)) (node (lf 137453719216282) (lf 7748272099076415275020) (lf 137453719216282) (lf 137453719216282)) (node (lf 3227907) (lf 409636) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 927848737299611694) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 74769341095944) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449960523) (lf 9076870017950147264524) (lf 7449960523) (lf 7449960523)) (node (lf 3457325) (lf 1098987168514752550) (lf 3457325) (lf 3457325))) (node (node (lf 59926672416805) (lf 136347495497763) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556295) (lf 1157533969039278148) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057660081) (lf 8781695092272004923406) (lf 132507057660081) (lf 132507057660081)) (node (lf 3408215) (lf 135255903092846) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134926016521) (lf 92369915805712) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655861) (lf 9371765730346996776988) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 945830694041731080) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372081034554964132026) (lf 10335371290) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 116560313417880) (lf 1144003926019784732) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228309039) (lf 9372026955618059157562) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 76970780295180) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 137447141163044) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651873420) (lf 918833290969448500) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874309) (lf 9529729038) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429734148749316948012) (lf 1071934784022020110) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3359035) (lf 606258) (lf 3359035) (lf 3359035))) (node (node (lf 11142328850567662002190) (lf 963883580894396494) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436465229) (lf 1157554862176436328) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 891795194289356822) (lf 139104933028053) (lf 139104933028053)) (node (lf 3195235) (lf 1107994367903711282) (lf 3195235) (lf 3195235)))) (node (node (node (lf 5033385995) (lf 119857706909712) (lf 5033385995) (lf 5033385995)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 137448081276936) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131228) (lf 8560172040397571784730) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330573015638421454856) (lf 981877088682983464) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 499745) (lf 1144050653250650184) (lf 499745) (lf 499745)) (node (lf 1810649) (lf 130851279847436) (lf 1810649) (lf 1810649)) (node (lf 3375385) (lf 1044950569250865188) (lf 3375385) (lf 3375385))) (node (node (lf 29140078370853) (lf 963877534855512118) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 137447611514916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 130851414065166) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293509) (lf 137452107808836) (lf 3293509) (lf 3293509))) (node (node (lf 7583703085) (lf 1135023665269669972) (lf 7583703085) (lf 7583703085)) (node (lf 12470404365078758056002) (lf 9076428662987640897544) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684412239320891446) (lf 130851950936086) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3408241) (lf 9076743947946906239044) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42333143932933) (lf 89620398800920) (lf 42333143932933) (lf 42333143932933)) (node (lf 138001528610971) (lf 927837185985019950) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278171) (lf 8781541966586139164680) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153061709118619838) (lf 9002956948562189631514) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50031738707979) (lf 954857689941966892) (lf 50031738707979) (lf 50031738707979)) (node (lf 614467) (lf 9298239990318203011150) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 8560181039900245147660) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 16509747238) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999399) (lf 1080966176089964602) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323589) (lf 14093533217) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696787118) (lf 9076680867865308987406) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3342667) (lf 127557442535506) (lf 3342667) (lf 3342667))) (node (node (lf 31339638579237) (lf 1144034163059310682) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 7305586267904576503816) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554793) (lf 891795194558070806) (lf 136905775554793) (lf 136905775554793)) (node (lf 3424633) (lf 1107994367903744070) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 65424633258007) (lf 1144046255204073488) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 891787497707962376) (lf 48934106488855) (lf 48934106488855)) (node (lf 13946306041455445753914) (lf 945840589646364698) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 5682272791614206427148) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 14093533220) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 963877534318641198) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468216364308684866) (lf 1157532865501102088) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16846266603) (lf 675618012786769934) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 129749620441126) (lf 3506479) (lf 3506479))) (node (node (lf 130304007577741) (lf 139648916504648) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 141300532330566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107209818288) (lf 9003074035555431710734) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3539287) (lf 137455463252086) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740205152083120300036) (lf 107214061027344) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3825639465) (lf 9371864809538799108124) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1098953083654029320) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 130852219371546) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 810740302842593320) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564859) (lf 1135019264605519944) (lf 1564859) (lf 1564859)) (node (lf 16980353229) (lf 9395552268) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 1062957271447273508) (lf 3244303) (lf 3244303))) (node (node (lf 12819030159) (lf 981883685752750132) (lf 12819030159) (lf 12819030159)) (node (lf 50033081294923) (lf 10066599958) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 891790796242862094) (lf 139104396091565) (lf 139104396091565)) (node (lf 3350935) (lf 15972810802) (lf 3350935) (lf 3350935))) (node (node (lf 104465417232526) (lf 1080977171206242382) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448841) (lf 1071986462344200300) (lf 5436448841) (lf 5436448841)) (node (lf 138555110105300) (lf 891795194289373206) (lf 138555110105300) (lf 138555110105300)) (node (lf 3342691) (lf 1108000964973576242) (lf 3342691) (lf 3342691)))) (node (node (node (lf 84671925944459) (lf 136350381572112) (lf 84671925944459) (lf 84671925944459)) (node (lf 9150418326558640242840) (lf 7527091331768779194412) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 1044909887320375304) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 9224254827052323602458) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 1116985077504344104) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 9371873843126332932172) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 882782497342373900) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 1108013059601661988) (lf 3490073) (lf 3490073))) (node (node (lf 10773132748219717271556) (lf 1116992774085738550) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388921925) (lf 127550328455201) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 882783596854001678) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3227975) (lf 129755660517446) (lf 3227975) (lf 3227975))) (node (node (lf 11879702701) (lf 1080981569252753494) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 639585917232857096) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 891795194289471510) (lf 136905775308983) (lf 136905775308983)) (node (lf 3506545) (lf 9003056050843736145988) (lf 3506545) (lf 3506545)))) (node (node (node (lf 81000834017453136196747268) (lf 963859940656201752) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 137451571470490) (lf 8855364992568851546158) (lf 137451571470490) (lf 137451571470490)) (node (lf 50033349713947) (lf 1098953083654324232) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056895) (lf 9003083049351756234778) (lf 1056895) (lf 1056895))) (node (node (lf 1270064576834265098) (lf 1080958479508570156) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1728707) (lf 8855419057754612645974) (lf 1728707) (lf 1728707)) (node (lf 1621361843598065704) (lf 945832893065281548) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326245) (lf 115454224252966) (lf 3326245) (lf 3326245))) (node (node (lf 57727112224777) (lf 1144016570873266234) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 17248878696) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991999184944) (lf 8560181040999756775438) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359055) (lf 135254024044626) (lf 3359055) (lf 3359055))) (node (node (lf 64324987412517) (lf 1135039060579942512) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 9002686722688942260232) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456441) (lf 9076689879462610255894) (lf 136905775456441) (lf 136905775456441)) (node (lf 3539321) (lf 9224317901636362715206) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407757334) (lf 6420223625954293252120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 1062924286098178056) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140411) (lf 10335076378) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 82209907429036952849072136) (lf 963859940924637212) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 1144016568389795898) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 8707538819708075819020) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 16375513124) (lf 3449251) (lf 3449251))) (node (node (lf 14832345243) (lf 1080971124630487086) (lf 14832345243) (lf 14832345243)) (node (lf 13826056386) (lf 1157554855733985288) (lf 13826056386) (lf 13826056386)) (node (lf 68726792478797) (lf 8559964868217642598414) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277107) (lf 1108000964973576230) (lf 3277107) (lf 3277107))) (node (node (lf 129754184654988) (lf 981896879892283468) (lf 129754184654988) (lf 129754184654988)) (node (lf 131405666967695) (lf 1071965571623272518) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867093) (lf 9224443971639603740686) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375457) (lf 1062957271447273522) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1376393) (lf 10939334672) (lf 1376393) (lf 1376393)) (node (lf 8120639529) (lf 8043618178033072422952) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 108860778528776) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672121417788) (lf 882790193923768346) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047979033067543) (lf 107213658587176) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325175) (lf 981902372551442504) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 1107962482066243596) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 945864778902454308) (lf 3440913) (lf 3440913))) (node (node (lf 12751913102) (lf 1144013272338382900) (lf 12751913102) (lf 12751913102)) (node (lf 50032947060747) (lf 1157562553523453978) (lf 50032947060747) (lf 50032947060747)) (node (lf 1135039063399415980) (lf 1098956382188912654) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473729) (lf 108864805060676) (lf 3473729) (lf 3473729))) (node (node (lf 130854635823246) (lf 1135020368882270286) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436416017) (lf 1157562559563251828) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 1107967979624382486) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3457387) (lf 1126035154961088562) (lf 3457387) (lf 3457387)))) (node (node (node (lf 42332338626571) (lf 734172511369134104) (lf 42332338626571) (lf 42332338626571)) (node (lf 34638576115739) (lf 8043699245025388494892) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384981) (lf 7305793433487435923464) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 8707755000186771390490) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007063) (lf 783720904101576748) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548465) (lf 9298140910026889052236) (lf 1548465) (lf 1548465)) (node (lf 1925315) (lf 1107962482066341900) (lf 1925315) (lf 1925315)) (node (lf 3293467) (lf 13153894438) (lf 3293467) (lf 3293467))) (node (node (lf 1324087979945549858) (lf 102259413696547) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 42336231399437) (lf 13154394180) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 1071934784022134798) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424585) (lf 137452242026566) (lf 3424585) (lf 3424585))) (node (node (lf 16174686381) (lf 1135024766928781398) (lf 16174686381) (lf 16174686381)) (node (lf 119861130453186) (lf 8559928836122088685576) (lf 119861130453186) (lf 119861130453186)) (node (lf 136356019486902) (lf 1125982378402398230) (lf 136356019486902) (lf 136356019486902)) (node (lf 3277173) (lf 9076861041537218084932) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112160656171146) (lf 1134996726496591896) (lf 112160656171146) (lf 112160656171146)) (node (lf 4094124077) (lf 9371765743541136310324) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 8707908112678497615880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 3355754532) (lf 2105599) (lf 2105599))) (node (node (lf 102814874558603) (lf 1144008874291871788) (lf 102814874558603) (lf 102814874558603)) (node (lf 46734143692805) (lf 9372026973210245202010) (lf 46734143692805) (lf 46734143692805)) (node (lf 16108036264) (lf 8707809035685718540300) (lf 16108036264) (lf 16108036264)) (node (lf 3260711) (lf 107757106135078) (lf 3260711) (lf 3260711))) (node (node (lf 128105521160329) (lf 113262784528456) (lf 128105521160329) (lf 128105521160329)) (node (lf 990906280989720716) (lf 17248977012) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507192107241) (lf 945833992576909326) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195219) (lf 134155988795496) (lf 3195219) (lf 3195219))) (node (node (lf 11363716799950966136868) (lf 1135043456478969976) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416787) (lf 7231817306008113594376) (lf 16443416787) (lf 16443416787)) (node (lf 136905641107641) (lf 8781695096670051434518) (lf 136905641107641) (lf 136905641107641)) (node (lf 3277179) (lf 9076870049835984470086) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 4630814725) (lf 89620398407696) (lf 4630814725) (lf 4630814725)) (node (lf 135252682408119) (lf 9371864807339775852568) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215151126) (lf 74770146443272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138004481663163) (lf 1125984577425555482) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14295670937) (lf 1080953531236483100) (lf 14295670937) (lf 14295670937)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 76968364376076) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 108856349179940) (lf 3178761) (lf 3178761))) (node (node (lf 12684861581) (lf 1144009973803499566) (lf 12684861581) (lf 12684861581)) (node (lf 48933166964805) (lf 9396297740) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930605) (lf 84671925010446) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391797) (lf 1126030756914511910) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 1135019267223158860) (lf 1433647) (lf 1433647)) (node (lf 130855844044942) (lf 141303619682378) (lf 130855844044942) (lf 130855844044942)) (node (lf 1675407239156768852) (lf 7305604289999667413014) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3490145) (lf 108856617779250) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1812045835) (lf 113262784528400) (lf 1812045835) (lf 1812045835)) (node (lf 12416639129) (lf 1144006672785145896) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 129751499767816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245757) (lf 1125984577425653786) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118209782161559) (lf 954855490918711336) (lf 118209782161559) (lf 118209782161559)) (node (lf 516145) (lf 1135026961187029064) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 9395847180) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 115454224449572) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 927841589735833654) (lf 1335331) (lf 1335331)) (node (lf 58829174300683) (lf 2105380) (lf 58829174300683) (lf 58829174300683)) (node (lf 1957999) (lf 9530064910) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 129755526299716) (lf 3178821) (lf 3178821))) (node (node (lf 3288719377) (lf 1080980469741125716) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 630578717978099720) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 10066935830) (lf 66528440148023) (lf 66528440148023)) (node (lf 3211631) (lf 9076689904751377694788) (lf 3211631) (lf 3211631)))) (node (node (node (lf 24740957921293) (lf 810737553325326360) (lf 24740957921293) (lf 24740957921293)) (node (lf 11585104751533025091634) (lf 9372026947921477763116) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368537) (lf 8707745983091911983112) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 1098962979258974234) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 972878684850667656) (lf 94568939323436) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2105521) (lf 9298276018015710412876) (lf 2105521) (lf 2105521)) (node (lf 1908841) (lf 9002893890470824935436) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 15570108454) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174565) (lf 954865386523361338) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 17248600134) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144046262788374734) (lf 882783597256802318) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3195211) (lf 15972810826) (lf 3195211) (lf 3195211))) (node (node (lf 1378131176279400482) (lf 1080983768276009050) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 51132995625029) (lf 675614713312362504) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 8707745990788493377558) (lf 66528440393833) (lf 66528440393833)) (node (lf 3252619) (lf 9224480030123436720196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 43433863553039) (lf 783715955829489692) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 9371783759039157452854) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 8781713103371979554824) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 130849265991716) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 95668450951214) (lf 14698111115) (lf 14698111115)) (node (lf 11953868501719538221060) (lf 9372081028500401651824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 8781713105571002810380) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 108856617779238) (lf 3424553) (lf 3424553))) (node (node (lf 127555698237576) (lf 117660831105096) (lf 127555698237576) (lf 127555698237576)) (node (lf 8707854109071898083468) (lf 17249026170) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074417) (lf 1107963581578166286) (lf 132507192074417) (lf 132507192074417)) (node (lf 3342675) (lf 134156257230956) (lf 3342675) (lf 3342675))) (node (node (lf 1499191) (lf 774702701744422928) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 8559982879317617229832) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854496202495295672) (lf 9003083047152732979222) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 3391869) (lf 1108000964973576266) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 65425170161715) (lf 927833887449874448) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 9127100424) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 882790193923653658) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113811198697611) (lf 89620667236380) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685107381) (lf 9371927874227233570870) (lf 12685107381) (lf 12685107381)) (node (lf 137453652033690) (lf 8707502790911056789516) (lf 137453652033690) (lf 137453652033690)) (node (lf 3252619) (lf 13153894436) (lf 3252619) (lf 3252619))) (node (node (lf 10478020867438799962124) (lf 954858789453594670) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 74775448043528) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 9076897039547911536652) (lf 8255266891) (lf 8255266891)) (node (lf 3522861) (lf 1107994367903711270) (lf 3522861) (lf 3522861))) (node (node (lf 33538124849165) (lf 136350381572168) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 1157552660737228868) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789224625) (lf 9003056021156922195982) (lf 132506789224625) (lf 132506789224625)) (node (lf 3424599) (lf 137454926381166) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40134926082057) (lf 107213658325008) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655849) (lf 9297996768450533867548) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 1044909887320277000) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135045110511911098) (lf 115459056353306) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 14228553880) (lf 774711505823563816) (lf 14228553880) (lf 14228553880)) (node (lf 8523341879) (lf 9298276008120105762874) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 1044912086343516172) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 891820483057057828) (lf 3244301) (lf 3244301))) (node (node (lf 10403111055) (lf 927840490224205876) (lf 10403111055) (lf 10403111055)) (node (lf 57729259970569) (lf 17248141326) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845393964) (lf 1107963581577854990) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3391803) (lf 14093533234) (lf 3391803) (lf 3391803))) (node (node (lf 91277957943850287122137102) (lf 963883583041880142) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465225) (lf 1157559260223012968) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 1044917583901655062) (lf 139104933028021) (lf 139104933028021)) (node (lf 3228003) (lf 129749620441138) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9597722763) (lf 119859854393360) (lf 9597722763) (lf 9597722763)) (node (lf 12416524441) (lf 9372062974519473537064) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 882780298319118344) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 8707745992987516633114) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573028833030774806) (lf 981891932425502760) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 401441) (lf 1144052852273938504) (lf 401441) (lf 401441)) (node (lf 1810641) (lf 134149814779916) (lf 1810641) (lf 1810641)) (node (lf 3408153) (lf 1062964968028782628) (lf 3408153) (lf 3408153))) (node (node (lf 29139809902597) (lf 981884785264377910) (lf 29139809902597) (lf 29139809902597)) (node (lf 99740291233316286277107722) (lf 311329) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856700463) (lf 134149948997646) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342661) (lf 13288161350) (lf 3342661) (lf 3342661))) (node (node (lf 3288670225) (lf 1144030864524427348) (lf 3288670225) (lf 3288670225)) (node (lf 1522263958689046594) (lf 5534662808028219293704) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684415537855774774) (lf 134150485868566) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3441009) (lf 9224317900536851087428) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217805837) (lf 918823944382414872) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466222637210) (lf 1080959575597318190) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909905995) (lf 1044909887320571912) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061709118554302) (lf 9224317877447106904090) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1270064574820999178) (lf 963864889196724268) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 680003) (lf 9372062995410194464846) (lf 680003) (lf 680003)) (node (lf 1621361844068098120) (lf 8707754992490189996044) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227941) (lf 16778215462) (lf 3227941) (lf 3227941))) (node (node (lf 57727112241161) (lf 1080971125435793466) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 14093918290) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 9224254820455253835790) (lf 1974385) (lf 1974385)) (node (lf 3391821) (lf 129756465823826) (lf 3391821) (lf 3391821))) (node (node (lf 64325255864371) (lf 1117024657037197347) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771155) (lf 7748308125674411048968) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554777) (lf 7748524306153106620438) (lf 136905775554777) (lf 136905775554777)) (node (lf 3449251) (lf 1126008766681661510) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 65425170161703) (lf 6862891440528599253016) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470535) (lf 74771757039624) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946297033705294348346) (lf 1062934181702828058) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 82208726765350394861289480) (lf 927848736091652124) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058221) (lf 981886979388538938) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 82472767504396) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 15570108452) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020239958028) (lf 981880387217866798) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1468220762355195970) (lf 1157533965012746248) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16846282987) (lf 7231799294908138962958) (lf 16846282987) (lf 16846282987)) (node (lf 3162419) (lf 130849266286630) (lf 3162419) (lf 3162419))) (node (node (lf 130304812884109) (lf 927853684363739212) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929432590) (lf 1044943973859000390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464106941382832) (lf 9076861011850404134926) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3359067) (lf 891820483057057842) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152083657170948) (lf 98966985670672) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825639449) (lf 9298113862040845713436) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1107960283042988040) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 134150754304026) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 152835740336151) (lf 819747502097350696) (lf 152835740336151) (lf 152835740336151)) (node (lf 17114325179) (lf 1144026463994478664) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 882782497342275596) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 1098986069003108388) (lf 3293455) (lf 3293455))) (node (node (lf 10335993998) (lf 1080962877555081268) (lf 10335993998) (lf 10335993998)) (node (lf 58829174317131) (lf 1157559254720086038) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057627309) (lf 78070291939342) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375425) (lf 16375513138) (lf 3375425) (lf 3375425))) (node (node (lf 130854635831471) (lf 1080977173353726030) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965261) (lf 1157559260491448428) (lf 7583965261) (lf 7583965261)) (node (lf 138555110105268) (lf 945838390623125526) (lf 138555110105268) (lf 138555110105268)) (node (lf 3178857) (lf 1099005860212703282) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1155085) (lf 138549404860432) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 9371765739143089799212) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1071931485487251464) (lf 8120901705) (lf 8120901705)) (node (lf 69827243729007) (lf 891797393581326362) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12416393367) (lf 1134999476013858856) (lf 12416393367) (lf 12416393367)) (node (lf 1564849) (lf 9298113888429124780108) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 891789696731332620) (lf 2105553) (lf 2105553)) (node (lf 3522841) (lf 1108015258624950308) (lf 3522841) (lf 3522841))) (node (node (lf 10773132750418740527108) (lf 1135007172595253302) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 59928820162635) (lf 409633) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584176538449985582) (lf 891790796242960398) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260743) (lf 130855172161606) (lf 3260743) (lf 3260743))) (node (node (lf 11879702697) (lf 1080981571400237142) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739748034) (lf 7231763262812585050120) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204310192311) (lf 82468338548758) (lf 140204310192311) (lf 140204310192311)) (node (lf 3539313) (lf 9076843027138708570180) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112711552835723) (lf 981874339165716504) (lf 112711552835723) (lf 112711552835723)) (node (lf 137451705688218) (lf 9150512897748741242926) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626072694811) (lf 8560235080896750436360) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 9224443978236673507354) (lf 1056893) (lf 1056893))) (node (node (lf 10537361547) (lf 1116987276527599660) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 9372026971011221946454) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 1062926485121744908) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 127550328553510) (lf 3162407) (lf 3162407))) (node (node (lf 89464347826477860678582280) (lf 112161125400648) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130305886822541) (lf 17248911468) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991998988336) (lf 8707754993589701623822) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3440975) (lf 137453047332946) (lf 3440975) (lf 3440975))) (node (node (lf 64325255864357) (lf 1144046257687216240) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804051) (lf 9076473698983914684424) (lf 14832804051) (lf 14832804051)) (node (lf 136905775325369) (lf 9224263832052555104278) (lf 136905775325369) (lf 136905775325369)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630585349) (lf 94568939282476) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669463) (lf 7600815246673852039192) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 1071931485487136776) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067163867) (lf 84667361706010) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 82209907429036952849055752) (lf 963877533110681628) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 8855355991966666555450) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 9076473701182937939980) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 16509747236) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 1116988376039227438) (lf 103914386186381) (lf 103914386186381)) (node (lf 14362927298) (lf 1157559253780561928) (lf 14362927298) (lf 14362927298)) (node (lf 68726792478765) (lf 8707538820807587446798) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309875) (lf 1126015363751493670) (lf 3309875) (lf 3309875))) (node (node (lf 1062952877965025420) (lf 1080976068271767587) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405532684431) (lf 141301337702474) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 9076897040647423164430) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408225) (lf 1071964470836232242) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11275534473) (lf 13086818320) (lf 11275534473) (lf 11275534473)) (node (lf 8120639513) (lf 9297996775047603634216) (lf 8120639513) (lf 8120639513)) (node (lf 972895731106496662) (lf 9127411720) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792886373586534460) (lf 891797393312727066) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 152837888065559) (lf 918826693899681832) (lf 152837888065559) (lf 152837888065559)) (node (lf 1564847) (lf 1135024762163740744) (lf 1564847) (lf 1564847)) (node (lf 6376087631) (lf 9395650572) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 1044943972181000228) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 837769597188259894) (lf 270365) (lf 270365)) (node (lf 58829040082955) (lf 2550431777) (lf 58829040082955) (lf 58829040082955)) (node (lf 1080994218401956012) (lf 9529868302) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3506497) (lf 13153943620) (lf 3506497) (lf 3506497))) (node (node (lf 1450033) (lf 1144027565989544014) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 630578717038575624) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 10066739222) (lf 2023543) (lf 2023543)) (node (lf 3178861) (lf 8560181070686570725444) (lf 3178861) (lf 3178861)))) (node (node (node (lf 24740957888523) (lf 756694357796782104) (lf 24740957888523) (lf 24740957888523)) (node (lf 67624193450035) (lf 9371864818334892130348) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885015) (lf 882780298721918984) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 9002902905366661087258) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12416393353) (lf 810742501865848876) (lf 12416393353) (lf 12416393353)) (node (lf 2105533) (lf 9371927886321861476428) (lf 2105533) (lf 2105533)) (node (lf 1925283) (lf 7305793435686459179020) (lf 1925283) (lf 1925283)) (node (lf 3326235) (lf 13288128550) (lf 3326235) (lf 3326235))) (node (node (lf 1324087980348203042) (lf 102265520717882) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 59928551710733) (lf 17248583748) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507191861423) (lf 1107963581577969678) (lf 132507191861423) (lf 132507191861423)) (node (lf 3457353) (lf 14093533258) (lf 3457353) (lf 3457353))) (node (node (lf 16174686377) (lf 1144031964036055126) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 8707502788712033533960) (lf 1744981) (lf 1744981)) (node (lf 1144050661371592886) (lf 7305793441184017317910) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3309941) (lf 9003083072441500418116) (lf 3309941) (lf 3309941)))) (node (node (node (lf 112161729912970) (lf 756694358065217564) (lf 112161729912970) (lf 112161729912970)) (node (lf 4094124061) (lf 9297996781644673400884) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 8781695088973470040072) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 107756703236132) (lf 2105597) (lf 2105597))) (node (node (lf 120407060603019) (lf 810743601377476654) (lf 120407060603019) (lf 120407060603019)) (node (lf 46734412128261) (lf 9298276025712291807322) (lf 46734412128261) (lf 46734412128261)) (node (lf 16644907176) (lf 8707908114877520871436) (lf 16644907176) (lf 16644907176)) (node (lf 3309863) (lf 945863679390810150) (lf 3309863) (lf 3309863))) (node (node (lf 101166882300040) (lf 116559171977288) (lf 101166882300040) (lf 101166882300040)) (node (lf 1062963875027648652) (lf 16509747233) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192107217) (lf 1044913185855455246) (lf 132507192107217) (lf 132507192107217)) (node (lf 3227987) (lf 135255500439656) (lf 3227987) (lf 3227987))) (node (node (lf 16443187381) (lf 1144050655733727352) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771141) (lf 7305604282303086018568) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812360920) (lf 9003056025554968707094) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 3309947) (lf 9224471024023693590598) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 1122313) (lf 107212584452112) (lf 1122313) (lf 1122313)) (node (lf 135252279746710) (lf 9372026936926361485336) (lf 135252279746710) (lf 135252279746710)) (node (lf 103367511432038939215052822) (lf 882780298319020040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663447770) (lf 10335174682) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 14295670941) (lf 1116982328255512604) (lf 14295670941) (lf 14295670941)) (node (lf 4228341815) (lf 8855419042361449857082) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 9395535884) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 115454224252964) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 819754099167117364) (lf 14832345229) (lf 14832345229)) (node (lf 57729259987013) (lf 17248124940) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722466349) (lf 8559982882616152113166) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424565) (lf 1126035154961088550) (lf 3424565) (lf 3424565))) (node (node (lf 26941189316623) (lf 1144026466477916236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 1157552661676752978) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1675407239156768820) (lf 82465922514966) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3514795) (lf 945864778902454322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 116559171977232) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 9371864816135868874792) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 130851011411976) (lf 1777753) (lf 1777753)) (node (lf 139105067180253) (lf 7305793443383040573466) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 954870334661230632) (lf 14429905047) (lf 14429905047)) (node (lf 1056831) (lf 1144034160575987784) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 115458116829196) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 129749620441124) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 927848737836482614) (lf 303139) (lf 303139)) (node (lf 58829979607051) (lf 108856349065249) (lf 58829979607051) (lf 58829979607051)) (node (lf 69826572574827) (lf 115458251046926) (lf 69826572574827) (lf 69826572574827)) (node (lf 3195205) (lf 130855037943876) (lf 3195205) (lf 3195205))) (node (node (lf 7583703087) (lf 1080980471888609364) (lf 7583703087) (lf 7583703087)) (node (lf 131955422773452) (lf 7231754255613330292744) (lf 131955422773452) (lf 131955422773452)) (node (lf 69826975031351) (lf 115458787917846) (lf 69826975031351) (lf 69826975031351)) (node (lf 3244399) (lf 945863679390859332) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42333143965709) (lf 819744752580083736) (lf 42333143965709) (lf 42333143965709)) (node (lf 94905178124558541550665754) (lf 9298276000423524368428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 8781532959386884407304) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 1125984577425850394) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1269787) (lf 918828892922937388) (lf 1269787) (lf 1269787)) (node (lf 1153025970829459632) (lf 9372062994310682837068) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 66528037642313) (lf 9076680866765797359628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 15838576678) (lf 3490077) (lf 3490077))) (node (node (lf 22542605918217) (lf 963872585778118714) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 606241) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788374702) (lf 8560172033800502018062) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3244363) (lf 16375513162) (lf 3244363) (lf 3244363))) (node (node (lf 1378133375302656034) (lf 1080983770423492698) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 64327135158341) (lf 675614713446580232) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 8781532967083465801750) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3277175) (lf 945864778902487110) (lf 3277175) (lf 3277175)))) (node (node (node (lf 43433863536651) (lf 878297595318222876) (lf 43433863536651) (lf 43433863536651)) (node (lf 8389107765) (lf 1144014369366540342) (lf 8389107765) (lf 8389107765)) (node (lf 137453719216338) (lf 9076861008551869251592) (lf 137453719216338) (lf 137453719216338)) (node (lf 3187075) (lf 134148203528228) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 107214061240366) (lf 14698373275) (lf 14698373275)) (node (lf 11953868503918561476612) (lf 9372081032898448162936) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8255283307) (lf 9003074034455920082956) (lf 8255283307) (lf 8255283307)) (node (lf 3506473) (lf 945864778902454310) (lf 3506473) (lf 3506473))) (node (node (lf 1044936280432255112) (lf 119857706909768) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695823) (lf 108860308766770) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 1125977980356083726) (lf 132507191877809) (lf 132507191877809)) (node (lf 3391829) (lf 135255768875116) (lf 3391829) (lf 3391829))) (node (node (lf 31339772796967) (lf 810731499300257808) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 9002704737087451774984) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 9076870023447705403414) (lf 2056315) (lf 2056315)) (node (lf 3416479) (lf 1071984262045827146) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 30239992635415) (lf 1144014369366392848) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 74770146426888) (lf 48934106587207) (lf 48934106587207)) (node (lf 67627146502203) (lf 891797393312612378) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 13892968591) (lf 107212853280796) (lf 13892968591) (lf 13892968591)) (node (lf 12685107373) (lf 9372026953419035902006) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 8781289767206029213708) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 13288128548) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875817996) (lf 954870335063883822) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 9127075848) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355992209000642732106) (lf 5682272792713718054926) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3359023) (lf 1126008766681628710) (lf 3359023) (lf 3359023))) (node (node (lf 59926403915789) (lf 138549404860488) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 1157554859760517188) (lf 61028197556239) (lf 61028197556239)) (node (lf 9445818464107210014928) (lf 9076842997451894620174) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3473751) (lf 135256305746036) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740061028098951421956) (lf 94568939094032) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3825655833) (lf 7822338307344378200092) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1062924286098194440) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052309766652090) (lf 127553684439066) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 14228553884) (lf 783718705078321192) (lf 14228553884) (lf 14228553884)) (node (lf 8523341871) (lf 9372062984415078187066) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1062926485121433612) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 107757106135076) (lf 3293453) (lf 3293453))) (node (node (lf 12819062935) (lf 954862087988478004) (lf 12819062935) (lf 12819062935)) (node (lf 99135754527527676485877768) (lf 891790800202547214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091627) (lf 9529769998) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473723) (lf 15570108466) (lf 3473723) (lf 3473723))) (node (node (lf 131403519221903) (lf 981897979403911246) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965263) (lf 1108013059601661985) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 1107967979624366102) (lf 136905641074869) (lf 136905641074869)) (node (lf 3260771) (lf 130849266286642) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10403029131) (lf 131952334995472) (lf 10403029131) (lf 10403029131)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 891787497708077064) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513899808129212) (lf 9002893898167406329882) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84628054252200188107210760) (lf 1080956280485314600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 8855365009061525962828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 135249326424076) (lf 2105565) (lf 2105565)) (node (lf 3424537) (lf 1126015363751493668) (lf 3424537) (lf 3424537))) (node (node (lf 10773132750418941878306) (lf 1080963977066709046) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 99740291233317385788735498) (lf 1056806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324271) (lf 135249460641806) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162439) (lf 115462009143366) (lf 3162439) (lf 3162439))) (node (node (lf 7583703081) (lf 981902377450422358) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157712302146) (lf 639585916427550728) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204444672215) (lf 135249997512726) (lf 140204444672215) (lf 140204444672215)) (node (lf 3457393) (lf 8707908145663846449220) (lf 3457393) (lf 3457393)))) (node (node (node (lf 81000833945388945089052676) (lf 927831143637172248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 137451705696443) (lf 1144009971320029230) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905947) (lf 1062924286098489352) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061708850118846) (lf 9003056027753991962650) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1270064576834273307) (lf 963877534184423468) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1614019) (lf 9372081009808703979598) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098088) (lf 9002902897670079692812) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260709) (lf 108856349179942) (lf 3260709) (lf 3260709))) (node (node (lf 57727649128485) (lf 1116994973108994106) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323533) (lf 17248698450) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 891790796511559694) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457357) (lf 130855977467986) (lf 3457357) (lf 3457357))) (node (node (lf 33538661834789) (lf 1117024659922944112) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368595) (lf 8559964864919107715080) (lf 14564368595) (lf 14564368595)) (node (lf 136905775554745) (lf 8560181045397803286550) (lf 136905775554745) (lf 136905775554745)) (node (lf 3473785) (lf 8560235114981610897478) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 13020446858) (lf 3473791) (lf 13020446858) (lf 13020446858)) (node (lf 65424633159703) (lf 8043483061248158040088) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 945830694041714696) (lf 52232641470487) (lf 52232641470487)) (node (lf 13946306040904549089338) (lf 1098962979258662938) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 82209907356971112272592904) (lf 954852741669879836) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058205) (lf 1116994970222919738) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 7231799293808627335180) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 15838576676) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 981891932828155950) (lf 10537361549) (lf 10537361549)) (node (lf 1468220762757849154) (lf 1044909887320236040) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 137454927315179) (lf 7305586271203111387150) (lf 137454927315179) (lf 137454927315179)) (node (lf 3195187) (lf 134148203823142) (lf 3195187) (lf 3195187))) (node (node (lf 103365905588364) (lf 954875282128011340) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 1157552660871446598) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818463007429755056) (lf 9003083042754686468110) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3391835) (lf 107757106135090) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11275534473) (lf 100066497314832) (lf 11275534473) (lf 11275534473)) (node (lf 8120639541) (lf 9372026939125384740892) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9127215112) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 135250265948186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 152837887819799) (lf 837761900606865448) (lf 152837887819799) (lf 152837887819799)) (node (lf 12819292335) (lf 1080977167783411784) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 1044912086343532556) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 1107993268392067108) (lf 3375377) (lf 3375377))) (node (node (lf 12751945878) (lf 1116991674574110772) (lf 12751945878) (lf 12751945878)) (node (lf 43435877294091) (lf 10335035418) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104127393965) (lf 945833992576614414) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408193) (lf 16509747250) (lf 3408193) (lf 3408193))) (node (node (lf 130853696299150) (lf 1117005968225271886) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436448785) (lf 1157559260625666158) (lf 5436448785) (lf 5436448785)) (node (lf 136355885252788) (lf 1044917583901671446) (lf 136355885252788) (lf 136355885252788)) (node (lf 3211625) (lf 1108013059601662002) (lf 3211625) (lf 3211625)))) (node (node (node (lf 15944059559947) (lf 138551552344080) (lf 15944059559947) (lf 15944059559947)) (node (lf 33539064487963) (lf 918828887084433452) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 1098953083654127624) (lf 5973286937) (lf 5973286937)) (node (lf 69827243728991) (lf 7748524308352129875994) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 14563877015) (lf 1135014319756378152) (lf 14563877015) (lf 14563877015)) (node (lf 2105535) (lf 9371900864724097204300) (lf 2105535) (lf 2105535)) (node (lf 140752254075088) (lf 76970780409868) (lf 140752254075088) (lf 140752254075088)) (node (lf 3244315) (lf 1126030756914511908) (lf 3244315) (lf 3244315))) (node (node (lf 30239724216359) (lf 1144014371850010678) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 2105394) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507192090831) (lf 78070292037646) (lf 132507192090831) (lf 132507192090831)) (node (lf 3293511) (lf 134153707094086) (lf 3293511) (lf 3293511))) (node (node (lf 16174686383) (lf 1117010366271782998) (lf 16174686383) (lf 16174686383)) (node (lf 117661972979906) (lf 7305550239107557474312) (lf 117661972979906) (lf 117661972979906)) (node (lf 139654621749462) (lf 945838390623223830) (lf 139654621749462) (lf 139654621749462)) (node (lf 3178869) (lf 8781713136357328388164) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112711552966797) (lf 1080953530968047640) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548349) (lf 9298140893534214635566) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 9002956938666584981512) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 9224470999834437779482) (lf 1056889) (lf 1056889))) (node (node (lf 12550643867) (lf 1135001675037114412) (lf 12550643867) (lf 12550643867)) (node (lf 46734412161093) (lf 9150666044325327929434) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644964585) (lf 1098955282677579788) (lf 16644964585) (lf 16644964585)) (node (lf 3211559) (lf 137447141163046) (lf 3211559) (lf 3211559))) (node (node (lf 89464347826477860678565896) (lf 112163272884296) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306960629901) (lf 17248927854) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279995991730552880) (lf 9002902898769591320590) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3457359) (lf 129757942218856) (lf 3457359) (lf 3457359))) (node (node (lf 11363464596172608782372) (lf 1144046259834699888) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 134704470319301) (lf 693629111821877256) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641238745) (lf 1107967979624677398) (lf 136905641238745) (lf 136905641238745)) (node (lf 3219847) (lf 9003056051943247773766) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 2483134469) (lf 102265520676922) (lf 2483134469) (lf 2483134469)) (node (lf 135802505322647) (lf 7822176175558769311768) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907527) (lf 1107960283042971656) (lf 65427317907527) (lf 65427317907527)) (node (lf 139105067032763) (lf 945840589646381082) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12147990681) (lf 981874339434151964) (lf 12147990681) (lf 12147990681)) (node (lf 16980091037) (lf 9150503897146556252218) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 84671790792716) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 16778215460) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 1135002774548742190) (lf 121506572230797) (lf 121506572230797)) (node (lf 117661570228418) (lf 1107960283781840904) (lf 117661570228418) (lf 117661570228418)) (node (lf 59930564993069) (lf 9002686725987477143566) (lf 59930564993069) (lf 59930564993069)) (node (lf 3326259) (lf 1071984262045827110) (lf 3326259) (lf 3326259))) (node (node (lf 129754989961356) (lf 1080976071694614604) (lf 129754989961356) (lf 129754989961356)) (node (lf 130855844044998) (lf 141302814277706) (lf 130855844044998) (lf 130855844044998)) (node (lf 66528305913909) (lf 84672461881366) (lf 66528305913909) (lf 66528305913909)) (node (lf 3440993) (lf 1098986069003108402) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 112161125400592) (lf 1138699) (lf 1138699)) (node (lf 12416639157) (lf 9371783751342576058408) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068054) (lf 115457848393736) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139105067245805) (lf 84667361804314) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 927833893154439208) (lf 12282175639) (lf 12282175639)) (node (lf 17114325167) (lf 1144031961552699464) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 107761535320076) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 1107994367903711268) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 100066497462326) (lf 270361) (lf 270361)) (node (lf 58829979639883) (lf 294945) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135037413930401964) (lf 107761669537806) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3522881) (lf 115461874925636) (lf 3522881) (lf 3522881))) (node (node (lf 3288719405) (lf 963886879429279828) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 630578717172793352) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 107762206408726) (lf 69827109511255) (lf 69827109511255)) (node (lf 3244397) (lf 8781541999571487998020) (lf 3244397) (lf 3244397)))) (node (node (node (lf 42334217674763) (lf 774708756306296856) (lf 42334217674763) (lf 42334217674763)) (node (lf 67623924949019) (lf 8855419034664868462636) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 7748515291257270468616) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 9076689881661633511450) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14563877001) (lf 819749701120606252) (lf 14563877001) (lf 14563877001)) (node (lf 1515697) (lf 9150666036628746534988) (lf 1515697) (lf 1515697)) (node (lf 1597603) (lf 882782497745174540) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 606246) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 918836589504331834) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 13288128545) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485263) (lf 1125977980355887118) (lf 140203773485263) (lf 140203773485263)) (node (lf 3539273) (lf 15570108490) (lf 3539273) (lf 3539273))) (node (node (lf 1080961229026328744) (lf 1144031966183538774) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48933972369477) (lf 8781289765007005958152) (lf 48933972369477) (lf 48933972369477)) (node (lf 139654554370230) (lf 7748515298953851863062) (lf 139654554370230) (lf 139654554370230)) (node (lf 3342709) (lf 9076870048736472842308) (lf 3342709) (lf 3342709)))) (node (node (node (lf 918828892453707914) (lf 774708756574732316) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107771) (lf 9371864822732938641460) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 9003056017858387312648) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 108856349081636) (lf 2105593) (lf 2105593))) (node (node (lf 120409073885339) (lf 819750800632234030) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953868503918762827842) (lf 9372063002007264231514) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 136355549880488) (lf 8781695091172493295628) (lf 136355549880488) (lf 136355549880488)) (node (lf 3326247) (lf 1044942872669356070) (lf 3326247) (lf 3326247))) (node (node (lf 127555698294953) (lf 116561319460936) (lf 127555698294953) (lf 127555698294953)) (node (lf 1062970472298815628) (lf 17248993398) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507192107185) (lf 1062927584633372686) (lf 132507192107185) (lf 132507192107185)) (node (lf 3277139) (lf 137454523727976) (lf 3277139) (lf 3277139))) (node (node (lf 16443220149) (lf 1144052854756982908) (lf 16443220149) (lf 16443220149)) (node (lf 14564368581) (lf 693629114372014088) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812229816) (lf 9076843001849941131286) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 3342715) (lf 9224480031222948347974) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 22541666230281) (lf 89620666875920) (lf 22541666230281) (lf 22541666230281)) (node (lf 135252682399894) (lf 6862963500321660567580) (lf 135252682399894) (lf 135252682399894)) (node (lf 119311441748167) (lf 891787497707978760) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663447738) (lf 107762474844186) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 12080873624) (lf 1134996726765027356) (lf 12080873624) (lf 12080873624)) (node (lf 4228341807) (lf 9150566947541339553850) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 882782497342259212) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 127550328553508) (lf 3293449) (lf 3293449))) (node (node (lf 14832607389) (lf 837768497676632116) (lf 14832607389) (lf 14832607389)) (node (lf 40136939708425) (lf 76974471397388) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 78067876003854) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359031) (lf 13153894450) (lf 3359031) (lf 3359031))) (node (node (lf 34637770711055) (lf 1144026468625399884) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855776862350) (lf 1108000964973576225) (lf 130855776862350) (lf 130855776862350)) (node (lf 1675405039931916340) (lf 10066624534) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539297) (lf 1044943972181000242) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1812062219) (lf 117658683621392) (lf 1812062219) (lf 1812062219)) (node (lf 12416622761) (lf 9298140890235679752232) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 134149546344456) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180221) (lf 882790194326568986) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 117659959230615) (lf 963862690173468712) (lf 117659959230615) (lf 117659959230615)) (node (lf 499769) (lf 1144046255204073544) (lf 499769) (lf 499769)) (node (lf 778273) (lf 127552744914956) (lf 778273) (lf 778273)) (node (lf 3293463) (lf 130849266286628) (lf 3293463) (lf 3293463))) (node (node (lf 319523) (lf 954863187500105782) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 17247584292) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129856929839) (lf 127552879132686) (lf 62129856929839) (lf 62129856929839)) (node (lf 3227973) (lf 134153572876356) (lf 3227973) (lf 3227973))) (node (node (lf 3288703017) (lf 1117009266760155220) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 8559919828922833928200) (lf 1728595) (lf 1728595)) (node (lf 1684415537923154006) (lf 127553416003606) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3285391) (lf 1062957271447322692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217707533) (lf 837759151089598488) (lf 42334217707533) (lf 42334217707533)) (node (lf 11585104751533025091610) (lf 9372080991117006307372) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1117012018962530456) (lf 8560181037701221892104) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 140204310388927) (lf 8707809043382299934746) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50029725442059) (lf 918841537910636588) (lf 50029725442059) (lf 50029725442059)) (node (lf 565315) (lf 9372081008709192351820) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 9224254819355742208012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 15972810790) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241189) (lf 981886984287633466) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 1056842) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080995317913600174) (lf 8707745986390446866446) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3260747) (lf 16509747274) (lf 3260747) (lf 3260747))) (node (node (lf 1378133375436873762) (lf 1117012565295038554) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 12544308438262711230546) (lf 82472499068936) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955258445145505848) (lf 9002893895968383074326) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3309943) (lf 1044943972181033030) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1216014781417381898) (lf 810737553593761820) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 4094009373) (lf 9371864823832450269238) (lf 4094009373) (lf 4094009373)) (node (lf 120960977617050) (lf 9003083039456151584776) (lf 120960977617050) (lf 120960977617050)) (node (lf 3195139) (lf 135247849373732) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868939) (lf 918829992434565166) (lf 120409073868939) (lf 120409073868939)) (node (lf 13691822274) (lf 630578723279699976) (lf 13691822274) (lf 13691822274)) (node (lf 7315742795) (lf 9076861010750892507148) (lf 7315742795) (lf 7315742795)) (node (lf 3522857) (lf 1044943972181000230) (lf 3522857) (lf 3522857))) (node (node (lf 1417261) (lf 131952334995528) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 141301337702450) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057856721) (lf 9076743918260092289038) (lf 132507057856721) (lf 132507057856721)) (node (lf 3424597) (lf 137454792163436) (lf 3424597) (lf 3424597))) (node (node (lf 65424767508519) (lf 83567715745808) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443482325) (lf 9076491713382424199176) (lf 16443482325) (lf 16443482325)) (node (lf 69827377979483) (lf 9076897045045469675542) (lf 69827377979483) (lf 69827377979483)) (node (lf 3441021) (lf 1099008059235991626) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3383707) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 65424633258023) (lf 1144026463994478608) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587159) (lf 882780298319003656) (lf 48934106587159) (lf 48934106587159)) (node (lf 13946306041455445885018) (lf 84667361689626) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 113261375774858) (lf 918823944650850332) (lf 113261375774858) (lf 113261375774858)) (node (lf 12685107357) (lf 9372062982216054931510) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 9076437672385918910476) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 606244) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020239958042) (lf 963865988708352046) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12027664488512367419458) (lf 9127862280) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16040960235) (lf 82472901722126) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 115454224449574) (lf 3457327) (lf 3457327))) (node (node (lf 11068532865974057410572) (lf 138551552344136) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61028197523471) (lf 1157560357318737988) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464107210014896) (lf 8781713106670514438158) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3490135) (lf 137455329034356) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143287027277828) (lf 95668450738192) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8120639543) (lf 9298077833243826683932) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 1071931485487153160) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 129752707727386) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 878297596123529256) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 1080976068271767624) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1107962482066227212) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 1044942872669356068) (lf 3211535) (lf 3211535))) (node (node (lf 12819062927) (lf 963869287243235380) (lf 12819062927) (lf 12819062927)) (node (lf 99135754527527676485861384) (lf 1157559254183215118) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104396091597) (lf 882783596853903374) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522875) (lf 15838576690) (lf 3522875) (lf 3522875))) (node (node (lf 131404458745999) (lf 1080977167783411747) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465169) (lf 1157562558757945448) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 10066640918) (lf 139104664330421) (lf 139104664330421)) (node (lf 3309923) (lf 135247849668658) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10403045515) (lf 131954482479120) (lf 10403045515) (lf 10403045515)) (node (lf 16711622809) (lf 9297969755648862617644) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 945830694041829384) (lf 8120901717) (lf 8120901717)) (node (lf 9445872510601273245884) (lf 9076680874462378754074) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10330573028833030774792) (lf 1080971124227833896) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564861) (lf 9298086866831360507980) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 137448349712396) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 1071984262045827108) (lf 3473689) (lf 3473689))) (node (node (lf 10773096719422698307588) (lf 1080971125167358006) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 2105382) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 137448483930126) (lf 69826438094895) (lf 69826438094895)) (node (lf 3211591) (lf 127556637229126) (lf 3211591) (lf 3211591))) (node (node (lf 7583703057) (lf 981902379597906006) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846519874) (lf 78074452492296) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672183) (lf 137449020801046) (lf 140204444672183) (lf 140204444672183)) (node (lf 3482023) (lf 8781695121958818873412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000834017446539126980612) (lf 954852741401444376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004373065261210) (lf 9371864819434403758126) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 1071931485487448072) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 9224434971037418749978) (lf 2105473) (lf 2105473))) (node (node (lf 10404369013426366930954) (lf 981879287706239020) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1630403) (lf 9372026969911710318676) (lf 1630403) (lf 1630403)) (node (lf 1621357445551554600) (lf 9076689873965052117004) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309861) (lf 4966465574) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999397) (lf 1135009371618508858) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 15570108449) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991999184976) (lf 7748524301755060109326) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3539277) (lf 134154512400466) (lf 3539277) (lf 3539277))) (node (node (lf 64325524299827) (lf 1135039058432458864) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330785989) (lf 8707538817509052563464) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456473) (lf 9002902903167637831702) (lf 136905775456473) (lf 136905775456473)) (node (lf 3506553) (lf 9076743949046417866822) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407855638) (lf 9297861658262689251352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 1044909887320260616) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140443) (lf 1125984577425539098) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907429036952849072140) (lf 954870333855924252) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 1135009369000837178) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 675616914885754892) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 15972810788) (lf 3416479) (lf 3416479))) (node (node (lf 12684861595) (lf 1080959579020197934) (lf 12684861595) (lf 12684861595)) (node (lf 117661570228418) (lf 1157552656710696968) (lf 117661570228418) (lf 117661570228418)) (node (lf 1941613) (lf 675618014397382670) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 137447141359654) (lf 3227955) (lf 3227955))) (node (node (lf 129754989985965) (lf 963882481382768716) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858267791) (lf 1062958372368515142) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 9076870019049658892302) (lf 2007157) (lf 2007157)) (node (lf 3318163) (lf 1044942872669356082) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1245321) (lf 102265520603152) (lf 1245321) (lf 1245321)) (node (lf 3825541145) (lf 783718698971414568) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 107761266884616) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 137449289236506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252047979033067543) (lf 92369916067880) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564855) (lf 1144027563506122824) (lf 1564855) (lf 1564855)) (node (lf 9298154428528259072156) (lf 1062926485121449996) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408145) (lf 108856617779236) (lf 3408145) (lf 3408145))) (node (node (lf 12751945870) (lf 1135006073083625524) (lf 12751945870) (lf 12751945870)) (node (lf 58829979623499) (lf 17248239642) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135039063399416012) (lf 1071934784022036494) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3440961) (lf 16778215474) (lf 3440961) (lf 3440961))) (node (node (lf 1071961176731410574) (lf 1135020366734786638) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 1157560360539963508) (lf 7583965257) (lf 7583965257)) (node (lf 138554908508340) (lf 1071939182068547606) (lf 138554908508340) (lf 138554908508340)) (node (lf 3309929) (lf 1099009158747635762) (lf 3309929) (lf 3309929)))) (node (node (node (lf 24740152582155) (lf 139648916504592) (lf 24740152582155) (lf 24740152582155)) (node (lf 67624059232307) (lf 7600977387255553949740) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 1107960283043086344) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634747966) (lf 8560181047596826542106) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 119307280507017) (lf 1144006675268616232) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548473) (lf 8855419052257054507084) (lf 1548473) (lf 1548473)) (node (lf 194620672196642) (lf 1062926485121548300) (lf 194620672196642) (lf 194620672196642)) (node (lf 3277083) (lf 409638) (lf 3277083) (lf 3277083))) (node (node (lf 1324083581899038754) (lf 1144021519950659638) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 59928551710789) (lf 13153894433) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735759) (lf 1044913185855258638) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342663) (lf 135253218738246) (lf 3342663) (lf 3342663))) (node (node (lf 11879686313) (lf 1135024764781297750) (lf 11879686313) (lf 11879686313)) (node (lf 119860996235458) (lf 639585918843469832) (lf 119860996235458) (lf 119860996235458)) (node (lf 139654621749430) (lf 1107967979624480790) (lf 139654621749430) (lf 139654621749430)) (node (lf 3195253) (lf 9003074065242245660740) (lf 3195253) (lf 3195253)))) (node (node (node (lf 94568470126730) (lf 1116982327987077144) (lf 94568470126730) (lf 94568470126730)) (node (lf 4094124085) (lf 9372026949020989390894) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 9224317867551502254088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056881) (lf 311332) (lf 1056881) (lf 1056881))) (node (node (lf 14698127515) (lf 1135014320024813612) (lf 14698127515) (lf 14698127515)) (node (lf 42336097181701) (lf 9298239996915272777818) (lf 42336097181701) (lf 42336097181701)) (node (lf 136355549880488) (lf 1107962482066538508) (lf 136355549880488) (lf 136355549880488)) (node (lf 3227943) (lf 891820483057057830) (lf 3227943) (lf 3227943))) (node (node (lf 128104984289417) (lf 113260637044808) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472298815684) (lf 16375513121) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 111225898279994892218925104) (lf 9076689875064563744782) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162451) (lf 130857453863016) (lf 3162451) (lf 3162451))) (node (node (lf 11363716799950966136882) (lf 1135043453861691427) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 84671522357256) (lf 14295916741) (lf 14295916741)) (node (lf 136905641238713) (lf 9076743922658138800150) (lf 136905641238713) (lf 136905641238713)) (node (lf 3244411) (lf 9076843028238220197958) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 4630618117) (lf 112161125400643) (lf 4630618117) (lf 4630618117)) (node (lf 104465954168982) (lf 9371765728147973521432) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426780905495) (lf 9127116808) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578660539) (lf 1071941381091803162) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14295474329) (lf 981891931620196380) (lf 14295474329) (lf 14295474329)) (node (lf 9298010295745849426076) (lf 9371864826031473524794) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 8559982881516640485388) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 107756703334436) (lf 3547567) (lf 3547567))) (node (node (lf 121508719730843) (lf 1135014320159031342) (lf 121508719730843) (lf 121508719730843)) (node (lf 44535120453701) (lf 9395511308) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930637) (lf 9076473702282449567758) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375413) (lf 1108013059601661990) (lf 3375413) (lf 3375413))) (node (node (lf 1062952877965025420) (lf 1117004868713644108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114363102445710) (lf 141303216980042) (lf 114363102445710) (lf 114363102445710)) (node (lf 68727329169461) (lf 7231817313704694988822) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473761) (lf 1107993268392067122) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1006739467) (lf 113260637044752) (lf 1006739467) (lf 1006739467)) (node (lf 12416639145) (lf 927833887450136616) (lf 12416639145) (lf 12416639145)) (node (lf 1108004270018969750) (lf 127552476479496) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139105067245789) (lf 945840589646479386) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429659287) (lf 927848736896958504) (lf 14429659287) (lf 14429659287)) (node (lf 2089151) (lf 1117012562409111624) (lf 2089151) (lf 2089151)) (node (lf 6376054863) (lf 108861046964236) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 1126008766681628708) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 918834390481076278) (lf 270353) (lf 270353)) (node (lf 50033081278475) (lf 1056804) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399170220) (lf 108861181181966) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 3288719401) (lf 981901277938794580) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 76974940848136) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 108861718052886) (lf 69827109511223) (lf 69827109511223)) (node (lf 3342701) (lf 9002902928456405270596) (lf 3342701) (lf 3342701)))) (node (node (node (lf 15944059559941) (lf 783715955561054232) (lf 15944059559941) (lf 15944059559941)) (node (lf 11584834534455804051482) (lf 9298140892434703007788) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 8560172030501967134728) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889967) (lf 9224263834251578359834) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14564139161) (lf 837764099630121004) (lf 14564139161) (lf 14564139161)) (node (lf 2105529) (lf 9372026965513663807564) (lf 2105529) (lf 2105529)) (node (lf 15705063586) (lf 8707745985290935238668) (lf 15705063586) (lf 15705063586)) (node (lf 3440925) (lf 14093533222) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663461) (lf 927843788759089210) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 13288611910) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773255855) (lf 7305793436785970806798) (lf 140203773255855) (lf 140203773255855)) (node (lf 3162443) (lf 15838576714) (lf 3162443) (lf 3162443))) (node (node (lf 32439284441139) (lf 1080983764853276707) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 9076437670186895654920) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 8560172038198548529174) (lf 2039929) (lf 2039929)) (node (lf 3211639) (lf 9076897070334237114436) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 9372026952319524274228) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139035) (lf 9076842994153359736840) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105585) (lf 115454224154660) (lf 2105585) (lf 2105585))) (node (node (lf 12550627467) (lf 837765199141748782) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 9372063014101892137072) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925227) (lf 9076842996352382992396) (lf 1925227) (lf 1925227)) (node (lf 3408169) (lf 1107993268392067110) (lf 3408169) (lf 3408169))) (node (node (lf 127555161366664) (lf 117658683621448) (lf 127555161366664) (lf 127555161366664)) (node (lf 1062970472097415308) (lf 16778215457) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192074449) (lf 1071934784022331406) (lf 132507192074449) (lf 132507192074449)) (node (lf 3293523) (lf 130857722298476) (lf 3293523) (lf 3293523))) (node (node (lf 134153036562613) (lf 702645106632753168) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443449557) (lf 7748326140072920563720) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302006923448) (lf 8781713111068560949270) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 3375485) (lf 1062964968028782666) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 40133852274697) (lf 107212852920336) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515577) (lf 9297933718055750565916) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 74771757056008) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663316666) (lf 108861986488346) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14228357272) (lf 1135014318951071772) (lf 14228357272) (lf 14228357272)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 891789696731217932) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 135247849472036) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730829) (lf 98966985834548) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259986953) (lf 1157559254048997388) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408012) (lf 9529753614) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506487) (lf 13288128562) (lf 3506487) (lf 3506487))) (node (node (lf 61026049777679) (lf 954876383787122766) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1157560358258262098) (lf 1712209) (lf 1712209)) (node (lf 1675407238955171892) (lf 82466727821334) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3162467) (lf 1071965570347876402) (lf 3162467) (lf 3162467)))) (node (node (node (lf 5033287691) (lf 117660831105040) (lf 5033287691) (lf 5033287691)) (node (lf 12416622745) (lf 9371927866530652176424) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 135249057988616) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527069) (lf 7748515301152875118618) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253401) (lf 963877533915988008) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 1135043453861691464) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 129751768203276) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326231) (lf 137447141359652) (lf 3326231) (lf 3326231))) (node (node (lf 417827) (lf 963870386754863158) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 127550328438817) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 129751902421006) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260741) (lf 135253084520516) (lf 3260741) (lf 3260741))) (node (node (lf 3288702993) (lf 1117009268907638868) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 8707493781512778776584) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923153974) (lf 129752439291926) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3375473) (lf 1126007667170033732) (lf 3375473) (lf 3375473)))) (node (node (node (lf 24740957888517) (lf 878304192119652376) (lf 24740957888517) (lf 24740957888517)) (node (lf 138001394393243) (lf 9371765740242601426990) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 8707754990291166740488) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619886) (lf 8781596019677272358938) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50031738724379) (lf 927836092177694764) (lf 50031738724379) (lf 50031738724379)) (node (lf 581699) (lf 8855419053356566134862) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 891789696999931916) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 16375513126) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128487) (lf 981891933633462330) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 2105418) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788145326) (lf 8781532962685419290638) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3293515) (lf 16778215498) (lf 3293515) (lf 3293515))) (node (node (lf 1482805) (lf 1135026963804553306) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 675614714251886600) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955257345633878072) (lf 9076680872263355498518) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3408249) (lf 1098987168514785350) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1216014783430647818) (lf 819744752848519196) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 8389107757) (lf 9371873831031705026614) (lf 8389107757) (lf 8389107757)) (node (lf 1126020867820241050) (lf 78074720927756) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3219847) (lf 137447141064740) (lf 3219847) (lf 3219847))) (node (node (lf 981886983818403978) (lf 927837191689322542) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14228693186) (lf 74769206878216) (lf 14228693186) (lf 14228693186)) (node (lf 8255299691) (lf 9224434963340837355532) (lf 8255299691) (lf 8255299691)) (node (lf 3440941) (lf 1071965570347876390) (lf 3440941) (lf 3440941))) (node (node (lf 26941055082509) (lf 131954482479176) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534087) (lf 130849266090017) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057856689) (lf 8707908115977032499214) (lf 132507057856689) (lf 132507057856689)) (node (lf 3359063) (lf 134156391448686) (lf 3359063) (lf 3359063))) (node (node (lf 34638307680295) (lf 954846689523597328) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416773) (lf 9224065665972369047560) (lf 16443416773) (lf 16443416773)) (node (lf 69827377979451) (lf 9224480004834669281302) (lf 69827377979451) (lf 69827377979451)) (node (lf 3473789) (lf 9003083080138081812562) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p41628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfc3388677150a19d45438a5f0ce62a24525851917562a062c98a80929f19dc33a84ed129d29f602586710cee2a1433a8a8714f6136c22591171409253e2c782ff0ce219dc5428675150e29ec26d844b14be19cc54484cb098a2e8428c8517149629f44a78379009601b45028a21222e08cc1168a1715030264538494f87fe0bfe338894f05fe19c454084c50996297c3388673151219dc5428a7b22320dbc53e51198a2e0bb45c251178ce619c45448281093219dc54283b3038e04dc33a8a870cce177c3ef87e10d1e1a4436a86b10212023c06d807721ed445604986b10d221b14063406b80d60032889d02f0e8944460e383b30add1fe63fd87f8975b164422384910bbe0f743bd87de97371b9c3a0c78f0e81297e52f8671129a253c26b4b958d2e1b2a598cba7172a119c5cd4a7989ba2da252fc6710cea2a1c3398a8914f2297c53885ab1507164c5b84a798cee19d433984cb098a0b64169818d0a6e0dc453c83ff0b5129e68898b7094bf141c338894d129e19d43398a790b52444c5d6902314bd29e628486730ce22a2426282d3059a026c510911104ce120453c8a8301be180459851138ce219d4543867315120b5c169859303ee29c2888c671129a253c8714739899e1ce453fc7eb0f3d297e3388677150a132c16c82cd0a7206bc1cc8a5f0a8629fa887c2e1007e0d02886c6770ce6141c297510b878e1dd600387750f7a1a1234cc7eb0d3144263768152a0ef19cc338861b08f20c5237ac6f520ee0c2a883c42b061d4416023800ca20719c42665101894203cc09050ff89d617e2511c48d096243e250fc1cf02e5287650e827504e2287a50eca1d04fe288a87ec4410cda089c15085b9058a177487dd0d70e5d43e686a810aa1ef0b3409740f181e2003287ac04500e5434625f90d107bd43c633484870c0612fc8788650a1e712fc84990f1a19a1e42877c2e9086543b625084cca1bf0ab486f4805900a201c3fb50eb879a11f2874c2d521cf0b240d450e58506098a871c0450019163633b858ca1c3126c24e83008e5b1cb416250df839606a286ec2e505fd03ae075800ca1b70b9418050d9808a01ba82bc6970f39290e334866d14851ae682b86b8a1af1a443f050d5897e1b543fd879283db0a6c0f650d3895601b409050d18f261dee3fd877a8f331a543cc84bea19f0b14849872b219b201c40250cb8fda1ae2864cec508d23afa0f6c26f0442075c16290c903d91c663fd8718a1931c643fd872ca18f03a43b986cd8fb21b32862c2551e39430e2848534a183073c145818ca17f036426482da8e371f8c38d50bd851607da85dc23d013942e614581cf05b542de28484d6a16b12a432350b3969a0b6a858cb4705b542be1538262a15b0b9c00650a9813a42a4052508985ca4222855c2432153116406c50a785ca0032852c2e509ad428e3ad8772a13b42743a4509185024242850c07f213f1bbc84ec7d90d51195633484b90ca9426e173842907a11c864038720a133142c26b50978cae1752187c2e7061d425633484bb0ca9424e3348654a12319ac24c82c502161cb4847c7fb0da94236337856d21170b143e287c70e6119ee33d8756a1130fbc1e750878ee61fbe3ec87eea10b12fc3c588070f211dfe403877e8eef1efc3b4c8070ed11a263bb859f0d121f4a3d9c7eb0f6519ee33d87b30a45420e376814e8f431e842675081815641fe37886bb8f7a1aea572c6770ce619c4572854115c11d363c7874c8d031a04003507da08a1baa83dc0070d0f1a24343468d8d1a1bd283cc6f5061a41de346874e8cff19fc16f8747061941d6171906e8d4f1fb4353506b85be0e0c835504f827a081c827904aa0e719dc33a84eca0bb1d343c786f2862b0b3418a850b0ce619c4169905ca0e30b8c207906f861a0f1c836c7470fda1dc2835c4fd0d051d6e3ec875aa0d30bec833c7390cf619e633c8006a0cb00640a5504b827a412a374c68d0dd10f1617183c4a0c740bc3b75027800e409c0a5501f827a407a830c78f0eed1e9626783c50f4a417e3de87748ddb133c37687ed0f414176131861ca0b70b8c1e381dd20b31ddc3c78712a03f067c0a94315862a19cc338901f0c39415e3f6870ca0ab05740a85053827a081c81dc4cf20760772828c6750ce20b5c16685cd0b9e10b410b504f82a64136808870ca097081c0ee50498f4a133a823c70b208b1fac36f5043a08240ec267504183d2076a350c7eb0d4140fe17084fd2031404e809875aa07b19d433983f10b5140ee3d287118f7a1c4281cc343000e1d6c81bc7d90d0140ce1749032a06b010c043503387de0c02341c68306891d7e3c7875ea0430b841a78342a0330d0c341d0190eb50c5633986710a12407c30f8b6b16be131423e84f709a240843d186830eb60b8422f8b6d165e01041a18345068e0d3c1bd838116a62d6418083c9062940c680d8758a05f1fac39c5021a0422d7a816c6750ce210a42e6502b85c2133a810c2e109ee4082814c007204f1b7c3f58678a04b134c268902380860032810c13d099d407e16982cd04c540763d0901b8fda1d1a80cc683202f1e8c26750158a36147457750138fb21e8a808c7ed0dd92e2616f82e11711403e5b4900d82ba2ce2805c13d02a5076609f81d887830b8c1e0500985b2401e16681a8a00b0ebc0e284df0ad9400e16c82d702e9) (ReplayFast.packedGroup 6 0x2a9426e8a3481e319dc338817b145a16c40788a67005d03c61698b09098a19c433b817b145a1b5409089eb0ce62be44f6800d01e22a0c8808aa117562bc43008bb10c43142431045b18daa2c242d8894f163d16c63338b090ce619d44ce8a410b612676338867702f628b404d8a5c929f19c433b8a090daa2c4c0448b270ce219dc58484c505a605ec5168121008e2c3a333c6710cee2c2450486d5098a0b4c0bd8a2d024227ac4f6894f0ccd1b56338867702f628b43398af90cea2bdc2c8859315a5199e5898b1f01124414593417b8ce219d433b8af705b20b3416982d702f6029c33390bf143608cc2278a090ce62be4140849914b22af400f86948ccf19cc338867715f20a0424c867515ee006c52c86671436113c4ce469582661b52333ca590ce619c433b8af9050212640998b090cce132c26282d905a62b3408386db0d2a2004319850f147529660bd80a7059a036c09646918ffa1a3e348868e933b04cc11986d5818e2674083468f8efa0f720bdc6710cee2c2416c82d302f6063452c417b8ce619c433b8af9093204cc0bd868f0daa2a1402c8a089507143c26584c505b20b4c51dc19306ea28ec0d74a77850212640cbc133021505ee3388677026619d457b86c302f6286c2278233018505ee338867702f629dc33a8673032e2b3404c85a91655065e33886750cee2bdc5418227032d2a0e3ef86710cee19d457b80b715d611043338acd0bb616e40cbc0b5032d05ee33886770cea2bdc0bd844b157905ee33886750cee2bdc116867315f2164c33387df0bbe1b0c5c08a1b0ce619c433b8af90cea2bdc2c981df161205ec59585b1129e29061ff8a8282f7136433886750cee2bdc16c82d7019205ec5204b81845a04cc22780c294f304d453c4b318cea19cc1f685a896230b14062872f0d8b1f8c3624b0f93d627b40064b0b8e5e0b12584c6710cee27b44f5800d0086011487b4ae7a1f60b1256ec6770ce2132c1cb855e95b704d488a4ad78d8a1f8c3584ad395ce026c53b4acd8ce619c433b8af90cea2bdc2c8859315ce026453b471d900e1c72564d0d502112aae11985db018e2a5e3f386c98f361b22544cb5316b20c6c5b44a878a0e156205cc0b901b12a16140810a94e31a5409a86c9018d290633b867114e2136c5204a718cee19c45388abc9507132c26283708d671b143f187948d271a4c3594a8187a6437253ec5070ab529ee0c6853094f3031c4ce810a94eb1c343ebc7ed0fad253e4a78a5d8ce619d42d44a5384aa40ea342c685000d292e33a86710b9d286606480bc929f0c044a78a190cee19d416c82d7013200cc51cc4ed02e90c061728300929f06bc33b86750ce619c426282d905ae294c8398a79129e2af45608a4b0a5e14240bd903d147211ec26e8b311575292e52e907305b20b5c0bd8a74929f253c1918a4a94f3294c83986770cea19c416c82d716122e045c1831f157a2b0426e817b1471297633b86730ce22b0c28b8abc94a741cc52e4a3b8cee19cc3388a3b14a62be252ec1af14f229ec53a86730ce229f428b851b0d2e297253ec6770ce619c457c8697147529d633b86750ce229d45d08af7157a29062708a4094f70b6416b817a94f30b9c33b867309960b6416985370a5e4434269818d0622408c1cc4a758cea19c45d08b8516220c8c5608a7189ba28e2533c6750ce6025c04a85b094bf16ac04d85a894a7146c52e4a3b8cee19c451d4a4b863a2e3251dc5170a3a2962180c3ff060128a617d8b9b029106be51481af0d2d28a60d786710ce62b7433b8ad714a614645b54a21a03a133a50bc1f10e321b0a503c1ff2119281610c8207032d1e7e3cf84ce8fc3133c8098340835f19d43388adb0cee2b5c3398537035e1f8486084ef14f228ea3f0c6730ce219d456d8add14ea286454141af8cee19c433a8adb15ae012c3f0801b140a06bc50b8a07143319d433985aa942f012c33986770fc2006c502850f0ce219d450c852f0a1216a450b809b1451286602586770fc2006c50281af0ce219d456d8ad7140f2e8c26d8aaa940b19d43388adb0ce62b742c9859114ea2b3404d80991452286409984990502042c2278233018e267636a87fb0d851f8633a867115b619cc56e87e10b26267453a47e18ce619dc33a867115b62b5c16c82d7035e05ec51d84dd174614bc28485ab174e1f840228a04835f19dc025850f0ce22b5c33384cb05b20b3426c910d140e04dc0e383b30ade1f2434a86b5011e01dc0d7839914ce01e45644a178ce219cc56e8667098a0b4c166813309320a0431988010d2a1b6c08480db04ce120454b80df15a51f1634987c48fc319d43388adb0cee2b5c26e81c50462143c3338a0700e20ecc2b787c30d221f842ef844701362b324cec6710ce62b7433a8adb0b222b3404d8a290502143c24c86670266012c08586db0d2a2004318899d1336438c502c5fb0ce219cc56e84c505a60b341338481152e1804569494f96162c2418d8b0e8ea71f9437ec7c70ea5065e33b86750ce619c43338a89150a2a1c53d83af0896136c0cb8a17026a08cc37e8a4b038214642b787c30d221b140638671032e285c53d801f14091bf652f869785b20b4c0c742ff8d2e1bf20cbc2ff0ce219d45438a5f05b20b4c4a78a810132025c5388a21045a29f40cb4a8185fe19c433a8a870ce62a04544494f929e)) (q (ReplayFast.packedGroup 6 0xdec187511788d20c44189837b08060d148518a22a22b1d6c1a251118526191a886c6370c4544260f4910183b2411e823814aa1ff08fc16d50fb8e7a1e9c29150f9802a051a87bc045214d43c63d090e18fae170286ac0c9013d434e3cc880e8a3f189c2b1851ea17f1c1c34550b986f60d0285ad061078542461a0834705f941be8518342975b0f0c83182fa95bb165c0ed4acd808a41ba555c2e721c52a861a9834094ff19242de4a2388d20f1a50dc383061928262b589ed8f8a1e4a403c5c3078e192422f86248d97113436547fb827629fa333c1c50ccd1fb609990f88fd704cc51147e3853e43c237ac1350de91f660998a1a8fa319b455547cd826627b23e3c66b17591ef609990908f6b19bc56e47b18cda28223d6c48f15411e6e3358acc8f1f19d487f4787847a42e239bc237042d0bd616e82f485f70b7417d45df8cda177a2eec66d0bb904260998108820f04cc08341038266040a082c1330209194633486508ca719a4329464f8cd2193a045c1370115023609b808c85f30b7417c42f785ba0bda2edc66d0bb518b6335862c828f04ec0a3430785be0c1a185c2df0615052e09d814a829304ec0a4414582760512049c1370125023e09b808e8ad319bc2b445678cde159a2b7c66f0add031e09a80c6818304d406040c3826a030a062c135018918be335862e8c6719ac319462b8cd618aa318c66b0c610d06170834086870b841a1433f85c20cfa19ec2e106790d1617083448ad719bc2b547278e6e1c9a381c7370e051b7639b86dc8e531e6c3c340078e52001a38ac7290e291b4e39486d28d7f1ca435f469f8e521a7a368c78f0da11af63c786bc8d4b1e3c352469d8f1e1a72282c7c70a091db63e3876c8ecb1f1c3b247078f8e1c1a380c7c70e011e0e3f187828efb1f8c3be47518fc61d423c6c7fb0f191d8e3fd87628e471fec391478b900e1e2a3d5c7bd0fa11b3e3de86ce8f4f1f643da46a38fb21a8a3cec7ed0f591a6e3f6869a8f2f1fac3e647958fd61eaa282c7b10a09133e3d384ce897f1e7425f47938f2e12fa3c8c795097d1cce3c984be8e631e4425f42c58e660b12345c7310589001e34580068cfb19f400343c385c60f0a1e3c2e3078d41061729022812304dc0484af9827e41020edc13f03b5054609e8150829f04f40a7430d85be0c32578c3af15f12b4e3398ad2950b19cc5784a35826e28d2246c48d150942863379110a1170b948705083847a287a83cc673216941de11e90bc95cb2c3c572458b8cee162a2c4c6770b11161e33b85868b0b19dc2c243cd85d20f321e5c2e907954016337900486270b9c189431185ce0c421e7c2e9079d0f4617483d08c8f19cc32345f98cea17e2332c6710cc917de33a85f68beb19d42fa45f38cea17ca331c6710cc5198633886608cbf19c432f46458ce61912321c6730c851906339864085fb0b9417e50578522434a397c16b0df30b1439787e30df11cd616284bf20ae1cd2837c10d01fd1cae39582c4a0d70b1439b8734a0cb0e4c1875055808601ca81dc13d20a940de28184fb1ead2b8e16f840f15c506c60cf8ed2835b06b416581b08d5300f4354502b808240761a7903ea02700fc83546d585be1b52382c8070e092ec680d86e08dab04f436a4baf827e416a571c46720dd2abe33a867101e22b8c26d8aae95c319cc338861c953303c433b8673153217fc5704baba0361c325d3d0a120152e8e33a86710b9e17340fc840315691aae3c786aa974304ec00c8a7e968f41dc5a34ab78cea19cc55f85fd156d1e163b687c70f092e7e16f830d0b821d2c3edc7bd0fb52e3609d90648fe31ef43f84b8796ea2d942078b5883bb04fc0ee47478fda1d1c184c2df061129fe0a586df899e29fc36f4a29827628a251fc6750ce203c457a84dd147d2a6e33b867301e22bbc2ff8a9a95f713e48244ab585be41e48054ab38cee19c457d4ab18ce619c455a8ab10bfa2aca3ddc7d90f752e16808873a970704fc81d4b8185be04f4884415382a61a1e00386870de5294e09f8a529657133c00386870f4d29ae16f830d14d3001c3a387ed0cf91bb63768150940b2dd416c82cd05ae0b4c8588a052165298633b867514d629a426d8a60964f1d642a587b98fda1ee258fcbaf173e2cc45c347a98f52133a589c6030c0228b2587c5470a8603c23d1c7a320552b4609e9082958f2b44567851914a12b16267901d0611293e0d786770ce62b1429f8a4f0a322b1a584c36b0a5d2bee5308aaf0a822ab2520caa9149a146455346a980fe001c81b86a88d97031c1928a410d952be633781c509be15ba57bc0d301452bc614a864495d70ed41cb456d8cde15b256ec1bb0ad52b4e2d384a50c852b3614086309587141c2b04abd89d600c2550c2ed07520d7a542c13304e6037c083410b826609f402c810a95070ba41f883ce8deb08cc22786b3897e1acc06146d58dea0542310c6d50c4114de0c683710a6d299e118816c94bb06a456e4a59864e1ade35b8a418e6e1d5251dc7c90d6b1e6c35a4a35838e0ecc0474a2da0e62da433986710cea2bec07884db1585286e24c8a85133a18ca504c1350466113c0618a970bbd27b624c82810c66041c4cec8010db71e6c36d494f965e2de412a8b4c8c4319cc33886208dab19cc33884c50902142430e466789ba08c42d8d08b0add05ee07886750ce2) (q (ReplayFast.packedGroup 6 0x16a42d5824b08be0f4c0ef8b4d0c432a640ed4315947e087428483bd0cea132426282d3059a2dd45b885d9062a10045a9895107b626f44df90e30c410c5616c82d705a60b341728a63151e441418a90b0951f0b6480380fc951741f40a7421d843a2de251fc21d147e2de2525c6770ce22a1a51fca4b16c928f617090189467141c26b498185c60b845c98b31173105ee4c0817a946319dc33882d9059a134c80481ab072615620bdc17b162628fa4c0c6770cea19cc4c08b130bfa2a7c55184dd146526063398a9b129e137451e85ff1461253e33a867315e617fc54e45378cea19c457a8b13154908762fd86750ce2253c10e850716da2dd455985d91581087610e894f0a6e0b9c2fd86750ce213145ba89510bb2260c5608ab721c612024a8c6770ce6132c26283710a5d08764a7853706220c4c1bd85fb0cea19cc33884c516be2dd417085030bb2260480b8abf15821d6c55b85fd067a11ec1e4821c929f2dc481e85fb098a0b4c166847b129e09944a8494f8bf60b4c1668265162619cc338894e92a319cc3388a8b157617fc55c494f952217f454745378a6e2e242fd80fd0cea19cc33882d3059a253c5af8b750a06176455f8ac10bfe09944a8494f8bf613242628b71166211ec2188b87156114de5c485fb01fa0b4c166920f16ea2d7c5b8850304ca25444a782d3059a09942628537207a11ec5665211827600648ff4a8da05e0be24a8c1990cea19c416c82d705a60b344a88a8d15221e842db9011201642c2907cb750bf619d4339867105a60b342ec8abf158217fc1328a8ca41b44ec186520b9736052a904c15502fa2b7a903c7f10c1948160cf814ea40700f483d5201a08a2b7a8ffc73905f129b646288cf0a82229207ec6710ce603f4284861d0c3613145368b4781f611f253ec9190a7e243a536c0fd149714245a340fd96f229f407e8b6c945b1fe43994a05a14228ec51a40fd8bf603f45598a0481fb0b3416982d705b242cc5af85fb04ca03f433a86730ce213148168a4b0b9a11ec5b281f90806119c54d8baf078e1de438a81d903be29b451685ab16e129b62a08a6ca3fb04fc26751fba0e62da28fcc467078d2c3e09e90169613100c2e04a6d8bfe29b2572c2051705019e01b806695bf00640a34ab396f2192c5ba462184c6188229dc53b099d28b633a8671145a2bd42c98591155f076454cd059078929ee370901102a129c634381508e8f0d043a3875881fb41cc07e8b5e94c719dc33984d31612298a07eca7d01fa2db2531c6770ce60b6416984d314f5298635886c5018d099e53882c481fb132c53e839516b20e0407e8a6116d103f65b484cb14fa0e545728b590702298c172867705a60b34557854113522acc5bc85fd15322b7c13380fd00192ace33b89a914cb0b9485b4a6394ca132c53e839514c5299653e8b6c8a6f19dc33984cb098a0b64169853694c72a24531480d8eda2032531c6770ce22acc5878a630a7e29928fbc31b05ee47d68898308a3e70b6416b82d3059a42c253ec6770ce229f28f8c5570cc947be11d85f6a3db048414680a2a3d7126c24051e9856604ba8f3c479079d29a65348308a3cb08e410c51e38bae17028f0d061078d477e1c0834097572eac0ec51dd8ff21cb28edc34f05f60d0c8ecc3d308be0f3a8ebc079012147561038150a3a70aa413151d1841a05428e7c40307a60f328e6c47907a1472e10481dca3930ba487151c785d244128e2c6850d9e038a8e1c4790c49470614581c905b545b6170916c8eef0e2c3bb856ca37f0c7c27451bd87b6167a8ddc20703b146e62ec859aa36f0ee42c651b586a60d3c66451b38192028a8d8c56309cd46be0aa81f902a146b6064802ea2bf104c8af51ab881e0c2a8d4c3b70621469e1919124a34b1d6c1a151a3a232288a8d0c3d308be0f128cfc403078546761e1919b88060c4a8ccc5d70b51465e201830ca32b004c600519388560c4a8c8c34f05f545b68b68680a31f1c44342518d879e0f3420e9174a05340a40a3518b851e191a8c1d18300e146261c68310a30f0bdc5cd8146a1230e0c848421d868e436a10dc21d0592086a8c2c15515a1460e148818ea3030fac1e7517f841a081c684517d840e2f7a8bdc45f08060f428bcc3ef21b945de27884ed048a17d28bac473099945ce3d9879ea2e307cc2d650ff821a2b3404f80a504be098487f516f87861dcc8b6c75b2171419e83382f6a2d70e0c3a6830ca2d3077c0ec47a386821d6c3d15167876e16228b2d0a30789458e28590a4a2c308248a4515f841a02ca88dc15b22352886510915d87020c328adc20d2015456686580b2841740c41a241fd841607f439a51578eda1e4a8aaca2106151f86170834f0fc1454e86e82fd08a2128c266515189e213b4122914f88a617d28a6c7f90f81452e00c8011183545260f481d8a28f17042708150a28b0c6c1855143819200ca8a0c5d90b3944be896912ea16b42d4267513f87060d0489ed031061944ee83683c2a27302c435d8684a26f004c83d5135a0f644ce38981d8a2631f142b6512d84be44b2897c50b0c4a188c32d863905b544b613082daa257116c05147df8fbe1fe4317512983b216743cb870aa24f0da486d5125869e004c17b5123816a0272033c08900cd44860ef81daa23f0c7418550b9a1720c4288ec169223700440a351198806) (ReplayFast.packedGroup 6 0x44ba266c00522a5132e002918c898b00148ba42db800a44b216cc00521d90b4e0028786859b0014266426b800a0b6a134c269058e09aa10ec03720f506be3a087d28327167c1e290610fa503c600c82f901072e6c0a4408189ba0522002c0f114c62d7c04182d905a61a5c0028009157e063c55d80751522253c46d4005800a0b9c00681af1572064c040910683270014173800d035e011c16c82d30106010c0c98a630d2e2d7c2628536835f08741668005155606ba166c0051572132c1cc9107059a19cc33884c505a6275a34bc4cb098a020c1ba821d0e8e2acc34b8043157e2aec037474796462d7c5318b6d070a1d1a4f7c9ef05f519de86686528a6f11f45628676835f132c1cc8b2314c62d7c0d78536958b2d942348b2e843b08740024ac1879211f255fc6730ce2134c30d4abb8ce619c416982cd09a6187407a826293af11f44eb4ab9859a04b40988047000a0b9c078800d0ce619c455bc4d30c3603ec30e4ab38106132c262837520820dba078c0f116f12a9e3178a5b9002295e36d81068d2f020c34b4a55821228d4528c6930db119de33b867314b6294452b851714a9296e0be86770ce6405455349ef82761ce2376c233089e177433ac56d05af1f143f2417b827a1bb2078d07301062dac078817b207a2dc2078c00502f640b45b480f116be140c17086750ce618a45ba85d913de1e84824879d0f5613a48dc80830cea19cc16c82d3031e2ce40a08a5a82f72da426285fb08f617ec16c82d705a60b34132817502f52ac62b68a3b01210016839800516d12ab610281d8955300f403f4aa78cee19cc56346b78d6e0c92552d04502911b7e09d80190dbe0522551c46907892a7e0208344953b006417b4a9ba0922a6638881d8952b41140a54a9383be293e08680a4949b41145c649a787e20f324c0c01f15b51d1e265834709fa0e6433b803f23f615944c0455f89fa1e8a29bc0830996131416c82d303260dd458d8353149e2db20d7c38516d900165c48b5f14c614dc00286710cee157c0cc84fd09b20b6416b82d3059a42c48078ad0800b2d640d78b5f14c613f45c480f106f60bf41a38747000a2b124a7c353163514de265839516be298c0788b590cee2db42b28381155906be0788a6309961314041836f16be14dc04182d905a606bc0c78a4c89930ffc86e41af8cee19cc5538519155103c633b8671035e03c44a789a70a16156c2ac819906f61322544d1850061132626c8b590cea19cc33884c905b20b5c16982cd0c3618741318a89216211e41728ba308622e1c4e684d681e303c45bc821d134d278e02084fd222d269e5b68b5f14c606bc33a86770aca278c17089a70f421e74272900d23e5269e27e84f9172d187e10490f0843b19dc338850b152615620d7c9a709b606bc27080f116f2117c33986710c3e136416982cd04c6087417384cb06222a4c8828398952719dc33882d9059a0e4c28581a90ab52a465b58b39030a2c6a547c28100b62b224ebc2630c3d269e0d7845f09b2136c270821d0ce619c416982cd129e187c30d84d104c6020c26584c5134e438c1ba49a785fa2a224c9c035001926064d387a2929f03c45bc421d8cee0b6416b8175118906be531821d035e0d1c17e8b5f0a6f0d3c5a9421d89fa2d7a0d7cb5f05c2136c26c81af2092133c82f875f067a0dec10e83111511087686e83d3078a0fbc5b241af810619dc26584c5027e00144c9834306de43743ae83d320be0f141f78b7c81e3020c33b84cb098a17ec0d780f114c613ec29b85ff0bfa18a410e894f13020dbc5678a9301f612024c0d0dd151e2dc44c0867713ae412482f83d305d62cc4548840307822d92548c0f10cee19d43388ae90b6a17341e28b1e951f17ec262847b16622dc24a7c0830cee19d426584c515da2b5423d917906dd08761a3853714c60bf431486750ce62d4c1a7894f043a2e624a7ca630a6e147427d82dd069e0bbc3fd8b3c8a6f06bc2fd86770ce6131416982cd0a6e11ec5778b13129d2976099827d00c62b2229bc6730cee06bc2fd82d3059a14dc4a7c265153d14de04186730cee06bc4f489e709ae17ec28684c5059a2c4c57784810a6e0c4c188842b072604c229bc6770ce6279c8e382d9059a297210ec1df0b5506be10e808316d6136c3148517035e17fc2fe8b710bf60b4c16682650bf6020c33a84cb098a2a544a7836f166211ea0d7c5fb0106132c26282d3059a06bc1b78b711662099423d8536843b2d7c26d85fb010619d433984cb098a0874531851b15b20dbc86e8a8f08f62bcc2338b64951f0f4c26584c5010619cc33a8ad906de27bc28182e116621e7c3cb859916e1087610e8a6381062daa10ec6750ce627bc28182e1043a292e8b98522843b0d1c1a782fd16a503f617384d68107020c10e80fd06220e4c8044a3f80320bea518c15d029d020e07e821d14620c442658399010642b210ed073043a03f416c82cd035606a4525808315120b94531800c843b08748fd49bf8032461a4a8d0630785087610e8951137e28fc57084d9151e2de4801817a951f08744a889bf147e2b84262905108f528fe09f86750ce619c416982cd04960994131861b0b9a173c22f8479080607e482d8b64937f0b6416b82d3059a42ca4a8c0fd05b20b3428381aa862b0f2423d421d8cea19cc3388a3f043a142418a861d0c36)))) (q (q (ReplayFast.packedGroup 6 0x52454c86e4a58b0ad433152c38c8e42bc30e52c1893e190295fc18b031209aa95ec6490b9d4aee3d5859ca5734114817879702920be4270859ca56f11a41a152b583d200641e186890ede4114817814b0a3a28fa959ca97018d4ac616e813b0f52006495452af9a82140469c52ad8802116404e52ab869e0cf2954c041000d4a9e0f491baa54b0f941e652a3817e028a950c515028d4a7e3a2830aa53b02fc015529ba3ea0be294cc2f922260c2a931c31b24c54a5e2eb8aeca52b432c058503988d2010481c529386620f12556c1e915594a4621483cca51f1d343a0918ca51b05242ca84e8a5170574944c1e902912e165c282f8a50f13f493ec34f13dd144694285110a270bec3a1873f0dd21eac289814a8a231454288814b24fa167a942c01902760b7482487a913de1eac374859f0a3a052a941d2150f514a0600c8b2aa4ff0cbc1999268a37b006428a8511029646f493ec7ab0dc949ee0fc8403212d47fe18d91fea4f3119c28187a4a4ef07e42e85275880607e42eb85d0a4e707a46a15271868e28fa937c31d02b603c2936c37b033215825d7c25508d62eba310c25508d61882935c1cd035149a63ba83c4a12300fc8484a9b827e2a6a30fc13f0c3d42d617190b4a0cf0b7483351178082445a4f6c66f13d92c4609a8b108b6304dc2d84a09826e2822916c1372459442e09f910aa16300fc85850438276410a52ec49714b91f8627e87e08d9704d436546678cda199a3f1c4b50fc5493e14d924ea49704dc92544bf874612fa92ac13f242d40b609b902c93df00644f74ac984de2b2257dc13b15f544fe01f913e8deb19b437a47d985021f62514c2dd14511f4609a87d0a49b071c92a4d73837635ca90ac2df2429019e0078066820b125c0824ac784fe2b1a3e6c66b0f991e3e122878ea47b113c92650ff876648f20bcc49921fd05de0bc82d502ed45ce28591728f0f141c3c349d78a0e275a56cc04115b11e6e24c879a8e6f0ab439b521d855e487290dc4572435499e15b8660a4cb0adc0984a91848e2a4255dc4a915752a162568a84a4c70f6c930d1ab081e44ea92fc57109dd497618d8a9ca4b70e1c0cf8ab4a4b30b2c16a8216a4af123c1ae52558766023c51d923ca4a7127c3215251839206a23c7c4570f1d493e13782210d1535ce2a1856c9ad335a46c083811ae51b0606282110e3a1b02926c2330bb9492e13881bf20d54926217831294c329840484b11889e08cc58852478a9e198a2d8c1c7076616c2922c48b0c5527b61d989ed2141490e82681508d1307a434483c28e4f1c9c401524186f61a0a91fc5070ae2156a91ec1c70ad548ee4ce81089413071c1d98a08a473192c2e14a5194a2024a91bc5e109d92d365a68342a46b1b6c2464a5794ae0b12919c733211e041a918c01d018d1f7e3ef85dea45f1b24061522d845e00740e182668f071e443c18418a4571a4c3455229a42a1d3c18452278946403c1665225893a44328e2c2050155455609991c496931b340714b0d85be0c6c8aa4b0196922c340ae8b009693056c0b48b48a447005400c835ea44303bc90fc4a10241487605d812c897f10fc25b84bea43709042d285f8a43311642005217807a001a1fcc3f307f20b3290ac13d000d144e289859ea4270a4c0e4818ca41f1b3407451fb8a1218d431151f3876e162a5b5c01316d547c63b08344a3bf0f4c05251c18322236a8dcc041070245748188ad8a31f0ed43a383d115de0f3a8c6c2f706560c228c3c3e121b9461627c879ea10f0f14843860a93df0b744f747a585c61e928bac67f0ee143e60c290f8a2e7195c2ac515380022e62897c15509e541f683e8146a25b0004823d04703b5441e2f085aaa1ff0a0431750f18bc213ca876d18f03b92a3654687449583126c560419588d60f1a0c8c19105a20652858c38314d541ce28091dea0c7071c1d9856ca0b70b9c2a783b70729414615985510cc940f6119844f018a2b5c048502d875a123c3c8501986920d343c8501588d60f12807c451062540361e19009a0c60be2569c28f15a53e968d4858a9f3f18d430e4f9d88220f0a7cccf9d1f3e0e141c38f989f3f3e941c18f9ea00f0adc097500387a6028a7cecd511a960e046a64ba3827e04f47674b9b86360bda5ccc3db16612e5e15a91f097270ac43304b898ab215845c3c1cd0b192df611c821696f30c8c17b4b75811200a234fc69f00512dc67ce831d1f1d2db621780bc86ef1c04392437386ee130c1b9469f8d3e1d0a5b5c31d05ed2da611e80a295eb2bd42744b5388ce2d4a5b2c31b05f12d7e22880a296b30e141a24b53868a2d3685183c6967b0abc05d81309673073c142826a96632c8c17d4b2f80960632591d06307892c7e208907496370edc2a981cd0b152c4e18d84e706122bd63a687ae95e702cc18686bf0e9d2bbe22882cc95db195c2e64ae983f202f2570c2a901f604b256cc50308da0d12341c2e10d0529c609e820514e12b1628c8ac495ab114c2fb4acf885a0f32564c29b04421cb2563c49900c61474084899d0c612b160e0856a820b016c0824abf8562172c3304abb852614b43224ab982320272559c42f061d2a4622d85f894c70dac17e49d78ae21e1c4a7c2b50ab11e1e2b8855c8e8f127425183ce8d2f130408d83eb0ce7029404f823f01b1001600291c08ce3001487f4537800a) (q (ReplayFast.packedGroup 6 0x14046e054438a023ca2a15c2dd285551062818dc6a87f15c4278543d8fea1832a1dc15509e14d5e16e9356a87314047b25437846e0862a1ac2b70cc950ce35e915ea8630954876516188260f6c82c9160a85f104c10493f7827e4fda91cc4ff247150b62b18548a85714049205429827e0b7453890ed20d2419c885815f02c209441268321284f10349fc53df8c6a4f7c8fd54258c6a16baa11c207203d502ea0593b88f0f06643c35241899e4184920542185e62caa920ca2308d20104920541d9dc613fc76e5351a83a4d426b8c041007a35c2a0fcf530a063daaa0ec13f20f544de16e9136a83709547b5541987b64f4609f93d0a82b50547c354179ebe13fc7ac54158a063d6aa09d0371ef945962349165256d1f4622787d0a1db04fc876541184aa3df272dc50109fe396aa07ce21260f00fc983533b83be4cec2d6519d87b646723bfc77f083549062019241061d50361ed87a49e1f11a47874c9186a23242a05c03f000d502653d8146a80f08d42d54ae795ce176aa02cda704123b82a01c1db03b209546e382051dc5500610282091e214ffe01e93f7a7ee1a1299ec1df26794ff62f0923709e6074c8b353fb827e412435d915ea6af005c9ab53f987b20f5439a53f78d7602ca91cd0490fb648e29fac11b00e14fce209905923954fc601f8d24a7df17842d653ed822a01c29f5c3fd0b5d4fa62f085cca7cf0d3c95b53e5880641929f1c39306214f861588216a71717449c585cca7bf186c9eec2ab0cc94f6e1208ad4a67f04f499f53d98a163d629eac62727a94f5e12a8e94a7ab077c2d74153840a054a9e9c469008213f41a7873ca7a30b7493453cf885e4192343c13b02ba1a1a9e6c2b50aae198a994c2dd06b6061499453cb8cc617529e4c2dd027a41a289ac20522694f1e0cf807ea1db081487653c58446492a3a9c5dd0ea60c929d7c019275d0db61b2836ca78714043d453c1869e13f485c53bf80823c829dec0411eb54dc627e937087970b3426283e907951a1e3439204a7770e3c166539f89fa0d3c09d939ea72304ec9c850b98ebe42e29dccd2507263b72949c0010e82418494982faa76f0b2c0c753b58082389a39ec73d05f54ece28083850d054ec62808f76a75f04ec9d353ad8a02133a9d5c99d0f35028605f80a0a7531bcc0a853a785ba2caa9d2c62f133a29da9d1c6630b9d4e8616e9068a73f00648b6539d88d240aa8b7d19b22dd4e6e0d4855ca7330ab40d450c7a18e0f129cbc77923394e56830919ca727081480f539180320b7499f538f84aa3d429c6c5d127170ac4331538988460c4a837c4fd20dd4086020846909fa408295bc041256d4dce954877926e54e1e23e8624a70b074c018506f869e41ba8f8c04107064ce48f85383847617e29c0c2a9025940a60ae9028a6ff0e0c1058a1aa6fb104416f8b2b099e1d34830931126f70cdc1e353798eca1e4a9bbcdc71b82425c6e244e58cde19b42725375866a0f1a8acd15903b94dce2088a22a6e313e47ac536f85be0e0c354536d80fe01f40cd809283471c140d14a97a47a2a5c062536b86364c22393c72704b941be020846920de4da61ed8aa2a0e71d84839473985be1ce29b3c6a50dcd465e1bd9196a6cb195c3125313830a4c4a83ec15d20fa28c29b1c3db1f394d8601c80068eeb04fc16f8774a0db4c248368f9ca6bf326c00b8e82a27710441ed913b26114d760e8858ca6b740149acc16b05fe1f2a5b2c3db16c94d5e01c907aa6ab3b6c0c28ca8a09b2ab48269336a6a71a9c03e53518e26076a271c79d09c54d3e20b820915e54d3616f8387033e1aa29a5c0bf01554d261258b82a68f13e459547398e722e6a9a2c15b268729ec0a451f5863a47d29a0c0d5005d4cfe01e8b2aa67b189c3714a5389f6294a99dc5d709d1480e16f9202a66f057499b5159a2b21c3299cc2df242d4cde102815092a3254451f5335815a02cc11280c6a667081c36a532588224c94984451387b607a428951f5a3ea2daa998c01318054cbe18d8c0ea65b3a740b18e70a51b05a4946532b839e063a95ac3db256926fe1918169137d4ca626790170f3e1d043d39045153a148426f8adea64f45643b85325a0da0f1a991c3db1d054c8612a84fb20851fd638a87f4a61744749858a9ca63f0c74184531d87b649a6234804124d14c6e2618394a6330c6c8fa925ca62f0c7494d531588d613fc3d253138a42137c0a3531188220c328bac41122ea3e72987c2b3025946961a38b308eeb1dd47ce473da34a1cf2986c31b208a40bc3ca8adf24ba4c2e28d84e6a6131044185436d86da0b32983c0411a314c1695c876e97a305740ad8bd0a607043404f530189fa1ce297fc34f17a54bf60d7859ca5f7128c03852f983a201ca97bc28b031d4bd60fb92f3851a027a978c2410bf128862808a20a5df08fc22a80d8a5db0a34145806ea5d71a7437352e9850607da95cc019257140267ce8013063a4022973c23f013d4b9669c84fd1a7d4b8e314860aa50b046c04f46e38296148c3d386e28a23006428851bd97620c22289c019250a46f428952e1a376416682c83c2a5bf0c74078520ba41628fa96ec36500e54b6e3a7830aa5b30ad42e752d7854e09aa96ac13b25014b4e32b861aa5a30acc2b052cf80e20a4403952cd856604c2965c11b01494b266a881e91b194b1e1da83109533) (ReplayFast.packedGroup 6 0x3a4a0afc2dd168209541258469008204fc0af8ee327a20f6c76f8f0524aa4ecc3b08edd2042142c32b8f9f1db53c1609f942b02c34ee4188415f85ba2d04126825104aa11a402080e5027e431c95492690cfa45540ef876107a60f6c80890211e0a4cdc538816102be07c438c8b370e593c167ba8f71284a3db2050c10101411be637c8ed49d6f0a1413146f981ca3d5475b8e87266e057437986eb0d1a1af4822939702920f4c37c4eb7840a03947aa81dd0e1a404499b8e869cf718d430d4b75893a14d25abc0e5027e0b747a1804108d22d04128824d1da63d1c5ab8b55218e29c4a14926928a608a40af8349284d054e09f8152968311a4020813f241e1a0237cc1df03ae1be2557c32302d22dd2533c05d00511beea178ee08df34d2c05146f782ba5022178c3d303be028a0b6c2dd02da1822072c0e50df213640b680191cdd05b600980190822081417886f30e26402c0a881dd03b206dc126822902da1bec37b86c90e3207c49b1913b0ee20c6494a46f981ca04fc16e93731daa182620882050c124c9c07091588c13081420893f683c7077c95140e581ca0b740f186090df20824209801300323a1c73d8a228df300647494609814e086c1de84391e9e104c1048941127e3b4c9fd84f709ad078e0f180e505ba1824209862128a63b52310c413286650bc38991cb22be03848658771078d1826770813f05ba3d74304804125520f4c86390ed0ec2077c12a90211f1250947bd41e381ca13640f183db0c4200640098e93082608249f983c304a209343b88779219640443eb87150162515c0ec822b1cde170c2e0915b02a219a40db86f914cd18860f183db01ca0b749e8860922c23a1a304c13f28ed078e0728e9105ba00647c293bd285d0396072862103c600643048e6f040a2d042348205155e18d47464b41869e13f49f391650eba0f4c388916927dd2abea28910707a6077c557460983c600643108609168239ba73fd06f1d192d06102801300322d049b48e7b8ee2432c6018313080602c405f802e96830064748460983c6103600c8e8483c7039431080a705ba078c2f0813f28a649a420183d30b9a17449f78659046a085a0f1c6211e0a188409f82dd263a3d32072c6090c423fcc84381e301ca10345d78b411cfd2ebe8cd8a22968308143b887792196404438a945703ba0764128824d02a208a45a0440d88d210320f1c6210c12421c7f993690ee21de486590110e2a3adc73f820528ae07740ec8251049a078c5a0c01309b2054480581b702da2d0437c40e59f0e11a402082550a06039417992b70eba1b3c07440e58a0603945d782051cf5421e7f9846900820b74a0c9275210e0f4c9f7913503be431c73f52759e023e1a7f9c0191e0b0b748cd94529e03140c88b46098c423c043044eb788d2140c001460988d23c1475b840d8a0618241e9840c9e0b3d349b487790e2a3c140ee825528f93c161028e749e033c04310440d84aa1032780c01900820b747f98f0108d2010484383d327de077c8638f05226b0954281840ca18f04fc89a5087827e49a27f9c01928313c067f994311e0118863108f431d0e006416e9389210e4e5c1e983db1eb64fbca2881df0c6e04fc76a820503b21c4c83d803d1a724eec188508780321c548438f5b155a3b52843c2dd027e485c38a86bf27123b5469c820503b2077c05993ef08060ff49dd830e9fbf0f6c0f4859d078649d40ec4f0d880649da695c5e115d91fd600c81d922021c4c0be874124e214d2310cf5f04aa11ac3fa80db077a120c6958f0d05ce18241e9840d09ee135c134895c8c13178412a846b202a18843b9877903be1fbc38a910703ba189c0fc92bd0c113c362f08255014e3be41028baf03ba100c38985d10b9a418432e9015042e0f4c11a93ee9a573f7c69583db1e1a08148cd8bae9a57095480a90870ef21c540ee820527c634aa7efc2551fbe0f6c80a87790e2a07741028ef88feb1fd47ac508784aa11ac01e90c68feb3d7c98a83db07a611ac12a84ff1eb610369f7945103be189c0ed87f50c15101e2f093ef0ba2173411a93e081cb1034203813f08d6095480a8621210e1dcc3b787790cd609ec366902f26c2039298acf5f027e4c52072d0c701ca000424c82fb05f20ea43f6547d9e0a3adc5568ff2a8f70d1c5d64a2185ba2882a16d42d2875430e31a90c2a8f315c42765477a4d23d72a3ac6350a6151ce9ab8712a4c30c6c930543ba02250ec0a7546f8296189ca37500d80324032a38c17d152951be0be8534a52b031c94a546da2260beaa35c41128d60ce419d8b1ea8d704fc5358335221551a616e84cf25262caa001c00300021e941798a3ca5674acc2ef546786363dcaa32c2051da94c9e2089327078d518e06a82cc951b0c6c546936aa8c31c8412e4a17942e031aa2fc31b02ba1b5282cc40f20b2412aa2ec4510ba1516e7a19459807632daa2bc13501552c8e2338b2323214c2620783c285e31d34830930905e23e72a2ac2ed060a0cfaa29c04108d2442a9b0c2dd002e4d82a28c5e10b514b8e27d92e2a7ab1c443f881db27aa182aa27c351147951362348f5ea8433d442818f429fc711a402082dd0f4a508451e4ebf88d63f8a75ec6350a5d39ae75f84ff1d79396e72d85031cd5512e2348a9ea893407c68c51a388d21de43b091a3153d511e1658664a88b))) (q (ReplayFast.packedGroup 6 0x24945748927175a3b5c1e8849b059a116442c803302aa2a640fc80a924ee369a5d6cae906263b4c2888ecf1cde3b7c0f48927003210446d38a19019207e45bac03302aa2a62574cecf1cde3b7c0f485110ff6249400c82eb09a6100c2288ae91dae100495a83c3094a128c76d876f28e214d2574c5110ff63b3c7378edf03d22494228804d07d60b323fdcecf1cde3b7c0f48511123e01341e983db05da3b5c49080a30e8e518a288c0811db201347378edf1d9e07a490481f7058e0a2c1478ae91da60c4c2668ed105ba2dd43fd80c901aa026410b851107b63b5c21483cf099645dca029161283a2a6a288cecf1cde006420181e909a624f428894051db610a429a947b1dad2dd60268ae91da60c4c2668ed10806020476c920903ee0b4476f817309e6114c2fa8429175a3b5a574c0811db248240fb82d11cde3b7c76781e916ea05cc27985d720ee3b4486e83d301320fbc2ce8ed70fa61f5483087151f3a0f0c0ec8da708062ba283bc0811db248245ba81f705a205cc27985d71cde305c008828d1dbe3b3c0f4831d20ee027c1e992fd05f1482611e824109e541de0408ed91dbe08fc04c81f712e60b441ed81731dae13cc1e684530bea2b3c9774b75a0ee2dd47685077a44e43725bac0811db201347378edf1d9e07a426980190ff608fc06480d5013207dc168828b051e41dc82287970292055427984f10bae16741ed8ed7079e45841668b750b1141de7678da7009a39bc76f81e90e161dbc9b18ed7079e1314166940308ea38423fdce6f0032020476c8edf1d9e07a4269803302aa41dc0b8814903ee1b9c146828f0e82027c1e982fb068e482429a8eda81033b7c04083111da648a486e8ed1063625cc1ed8ed7079a100c94f8ecf1cde3b7c0f4808106223b4c91490dd1da20c6c48f801916ca134c822902f0292052c92e815502fa0d1c90487faa45302041888ed316ca01347678e6f1dbe07a4913891f0a2a0c6c8a0c4cd1da12d9626c8e6f02ee305c18f8169115d145648f8923060a249a040c04d1cde3b7c76781e90a2a2d9476890dd05fa0f4c25180810f2e16748a085d71dc2483e2e683f5220502065b28ed121ba14540408ed306f63b3c7378edf03d21c2c907831f182e489c9148926a4ef02f493ac459059948a67678e6f03d20fbc76b841103b2476c6d35227813200ba5b2c51501023b4c1bd8edf06362d94907c7450611476e0fc8a1896cb39bc00c8ecf03d240bc95c8b6507a60f3476b451581023b4c16f837b009a39bc76f8ecf03d204e42698403099a3b4400c831b123e0c1c3a2901b208a40bc3ca92b90f4205240a5925d251a05540be8515068e305c3fdc0331db608fc29a85d9851e07da040c04d1dbe3b3c73783130806176476b80811da2437491382fc8bb3136476f8ecf085610a410d94051dc2176420e85f3129102060f483db260a0f0a026c04d1db2131c7378edf1d9e07a48ed920f06223b4c3fd834707720d8476880190636497448f897d0e864bc4374808113051fee90783111da63b5417091db1d9e39bc0f484d305fa3b4400c831b12d625bc19583810ff63b740be85730a65483e76a82e123b639bc76781e909a60ed41db82fd0a663b440be801902961fec37086e70a02406c3a08edd071a3b4c18d918ca3b73b5476d8e6f1d9e07a409c82e109fa1ea426790170dd21d043d391db076a0edc17e8ed100320d3c17b814909be26528edcedb1cde0c449048ed324ba3b4417e83631952064400a9313030a2362892d3012249013602684c722ee0edc2be83111db63b4c8ed9209868e0bf49078ed0809b48241a3804d09da0bf42be8ed11db6483e1a78ed4809b48241a382fd1da2013476a834f1db615f41dd404d9cde48241a382fd1da200642f485d71dbe483c7698ecf03d20edc2788155009a052448f86e505da4aea907c31308520bf42018ed7175a3b42904d2090bd248a47698311076a0edc90752299dbe48242f48ecf1cde07a426991db241e0ed4278804d123e24ac4918305124e171449885590a7e3b72026c15505be39bc76f8ecf03d204e400484d320ee07dc146828f00de14c46548edb002a06140a48875104a41140268678a41f3b3c7378edf03d2134c490899503ee0a2c147853311b6266428c8edaa41345a476991db09d9020e04182f6a3b715dc1db83b91dba262c1c08ed4a2d346a42764bad9d9e39bc0f4801909a60f6c95a9397175a1a2476d86e9068e51ba8b0cedf0ae215dc76d84c5059a3b8c96087470c523b541a78998a2bf3cec0cf8ed0a2b7243c4688519122945660cf8f28a2770c740ad86d4a27300fc9d9513585c24f0a885c03f26fd43b617093aca10f04f49a6500385c24aa27f9c2e3221527b609b89ec941319bc50445b18cde16c2782c2df245135ce6b98f568fb319ac3ec4a29803228a26b9c4fd27612d5e1d28d72968313f48ed42d985b2029237dc3f705991be611f81f683c702c40f181d8827f081409f90c703c644e2206c10d013905b6904905481cb02fc801400380061044072831b26d64c943a584690d76519405940e5800603940b68ed882bf0b9c811400382be0064206801719363a1c23480db014e000c2808e8f02560e4c9879034881b10340afc15f16ad188624d80a482bf0b7437c804102be1bec37c815f05ba0104072813f0c4219f47b99011266e) (q (ReplayFast.packedGroup 6 0x428c76a80cf059a0ed418982d901a23b4c2d0840f21ba27144d08ed1066a0cdc94040d1868e0c841e88ed7067a428c0678081059a0ee406884ed1db10fce12a895c81a30d1c19083d11dae0cf485180cf1dc2020416683b906263b4c20789cd12ee136c4e440cf809a1fcc55d8ed907e602f406780d1175b13cc574c4ed03a605ca55dc3f3017a033c1898b651da50fce886804d1d9e07e40ec87130e820fcc2d682350ac90fce0268e6f07a60fcc91447f38be2116c385c0bd0acb0abc10c433d9daa0134190833d0baa07e476783d11dae0b8c26985650c4a186c31a824b1db613f45c14565809a0c8419e85cd0bca17842ea81dd07a23b5c7378ee308ce277c2d085a3157624a447381411182028c0bb81750192496219ec1dd01020c841e88ed7068e19243858ae91daa15947718bad08ce140c3f989c50ebe0cf41bd830f1da6483e182897a8acb013431a86571db63b7416683b9076a0c4c91b8ed31db20e042b289a8975b119c281860695d30c8402685e30ba20f4476b82e31d9e1c2c0fc910d03b21c445748ee30c922eb2886c04d03be40361fb85ac975b077438787ef175a40343034bad86420f445d68ed6a01b140c76a4ae9809a39bc31a86571db62bec76e470b83ba020419083d11dae01344e789df077e270437d82d9939e0ed4189898505b226ba0eec08106420134269862703ba092c5748623138a3b8c88685ff13c2499c52f85e3059a0ed4189897b134a0b661828ed283bb189c19083d11dae134c0ee8623201a25720eec62701020c841e88ed7009a0024269870b1dc6186c15581dd214604b409882d90ba2178c2f085e5059a3b6416d83b50626021c76981cb00622d9216cc2170b8e501a0eec6270e163b8c91384d30c360aac040832107a23b5c02681dd05b2295610c8235047616aa16cc2ab009a02f49078ee10012134c22d8247059a17dc1dc831309e23b4c59c840f0a6201bc16c41dd8c4e1c2c771922709a6186c0408ecf06420f4476b8347009a04e432b8edd03ba17442f182cd07720ed41898ed51da6140489a90ed07021c543af89a50f4626a4444883703b6512c887848b007609e452a41dd809a3b3c73781f90b8e07742d4871307a61d041ff9229947e3b42913c4d30c360aac14380ed04c5483e2d580990b51428e6d38ecf1dc2086ca028413127d1c2e2fd8081009a134c154826505060a142d785ab08ae1c2c76d91870a611c2e1e9804d0e160ffc768470b89f60d1c4f78e6e81030c84026858f090a12ac25184a9010216bc385889513be0a040fa90a30a1e0dcc02581970db6200431785fb221a25748a0c2a904c9443676780090496095407f8e10a147128c255832101023b4438584a913be225402685af03be3b3c2c7813909a61f343ec947303b6092c12a910d1dc51c2e76a8e6f0642128c0408ed10032013425485af03be12ac76783d11dae0b8c1a3858f0272134c23384691dc6443412581db0e261c443a082fb077e412444889cf09fa1f32190c347064212ac251874709523b5402685a90b5e077c7678ed70982100c269870b0496076c3899061078e119c771809f0c3641de05b85c508691c2e026800909a6443407f8ee31c22140c851432188060d1c0268ecf1cde450476b832103be1324768895107a616b405285af22c23b54913836f06e2483c8fd8acd0e1641da913c13909a60ee41da855906223b745108ed2a41f0dbc1b88635021a09a283bc4d320ee25728b0c4530b8a0b3496384308643013419086bf89923b42190cecf22823b5c1718403009a39bc09c801906421de43d483c70d7e0524372871103b6092c3028ee323f61cfe76d84fd1da91afe0aa86bf0e5b00c460b46bf82aa013473781691db213cc27885ed230d0c861a391411dae3b3c2018e6f12a20f5400c8b43168a1afc3748715029605240ed81d9037a09c414d8223058a1cb436486db0e464584190873f1b4e4cd401180ac8e7f05541a38e6f0e7e483c0b49143182d483e0aa8ed909e2461e1dc82cc8e7f39bc21284531da613cc92e8ed886432d145a1829b1616435c395871d0e5a1c8c12583d51d9e0b8c026858f0272134c39d873f0e821f5c82f84cf078e1814771825d0c4a000c232864904224fe42de83210bbd45861718139123e25ec17b848d0e82220c26780950c0a218412e800301854506541804ca147288c85192b6a0ef1894806cee3175b119c76a4ae98496134c31386010c463b8a3fdc3db20191c2e708851184aa3b8a16ccca91cde3b6c0c8818511c502061e68ed721b639bc845912706ce32a40c88edb030a239c47083bf11c501360268e6f1dbe3b3c0f480811db2144448f870b182e0b6418989271da60c7476890dd05fa0f4c2518ae91dae10442078da71dc21fec88185d50b9a07e42eb91288ff7437422c845709e602f427681d3046e05ca16cc511009a3b3c7378edf03d21fec76984cd1da22eb449283db1dae0f3c20e82d8975b3b3c7378edf03d2144402684cd1da2002422882cd094e128c4908ed506a201c465447fb9cde1c2c60b8ecf1dbe07a4288891f009a0c748a0470b809a1fec76884cd0ff63b4486e82fd09460f4c288804d1cde3b7c76781e90626249c7698ae91dae10442078da71dc249dc0fc81d90e161e5c2ce85d7241d2ba68c382cc8ff714440268e6f1dbe3b3c0f480190ff6) (ReplayFast.packedGroup 6 0x12b4090432184521caa183c01902760b748ff42d98ae20596299852f0526129432141398a164b4a068c31f14d10136068804c8103126c577404d8102117c1f98407080604e476b83c70ede411402682cd093e0cf2026c08108be101c20181391dae0f1c3b7904502ca0fcc16c804d1cde0c840a4815509e613c42f083b7062210c209cce6f080e4374768801905ba059426c808108060b6422f804d16862d1476781391daa0c1c70884791dc6140c2de8ed30f4241243d48a9b20364f54374829b0616093c0a58149063a06f4111872e8b7b3b5404083071c2211e4771850307e6101c23a82cd21ba3b4416e816508063b3c215842922d2369c77085d70c3d0c1e76a808108be013476780db00820c1c77184810a06095424f93d50dca0cf2183d0dd1da205941f9808108be013409c84d3098a0c1c80e8eda860f15f431a85310b5e14bc1b68167a18213c20b2c40702ca3b5c86e8ed11db2100c19081670dc21b9c372904520361d0438883071da610ac2de430785ba04e418d8b9b0f3e443418345bd880e4374768840305b23b3c0ec9405085245147694167864239bc76c82d9029205540b4872c82cb39bc76c8081080e100c1f982d908be013476783bd078e1dbc3bc90450e2a07640fc81650b52127c190814902aa05a460b8033019210d435f85ce82cb0b64767808108be101c20183c70ef21c540ec81db05361dbc8229061077a39bc76c83f3009a2d0c5a281390b7a127c2d180a3048e17dc2d985c512620c840a5814904e205940b3872b1daa11ec86690ed0bf6193a190c3211cdd16f61258081080e0fcc02684d30b5e09042fb85c50c3a0cf423d432180320c8219ec2d9010239bc84584a1093a3b4419e8b8c880f101c1898ed2880f101c1bd83cd1dae020422f804d0b7a2d948388ee096cb1784a2885cd093e1afe307847a8b7b4664203837b079a3b5c040845f163e369a203c3cd1dae020422f804d061e3b4c2de8da72146101c76c932506361afa2dec3cd1dae0c3c769808108be16f41e3840f1dc2411c16c804d0a2a2d9411f8ed90bc248dc27981d3244f03240b945bd861e3b4c3b887d705b23b3c3bc871503b607640fc85bd009a17442f0919996ca3b62886c32b1da916f61e68ed701020134770840f221a192493385bd0c1e4662886c2d9124e092c02684d313a616dc4e685a3139e18742ff8ee296cb411c0648b64a08f027c1e68081094203bc23e4abb9332470428c899487e70fcc21d804d0b1e3b3c55d83cd083a107c21084551da6086ca0284c910b624d44a48ed104660c6c18e92b295770fcc16c808108be01347378ed71576100c22a83c709921dbc7689045003205240aa84f300663b640b48c1695773b5c026833703e60fcc2d484c101022aec2e685d10c1e0ac423f8217019a40ae077809e9577428c3f9c0cd0e150fce02684530bc61fcc1e683f2866f44ac2d642d985b20204026833709360fc423d433785b23b8c76a8503066e3b440ef808108be013409c85af093e12045278ca90076513a53ac03b06a20d0a1f9d0a31dad0cde264804c85b3034416c8321a1ba3b4216cced505b2384402681df01a216bc31a8edb0102117c09c902a85b30bac02681df01a216bc31a8edb0b5a293c76a8373069e0c82068c08108be0134737800907a6126c1ff83f11da23b5c00c8b31068e3b541a88ca908fa033e0868070810301347378ed5019e03441e982d907fe0fc47688ed708ce3b8c04081df0b5618d49438eda8103134c0408ed505b2013406883f11dae119c7718ecf1cde0ffc7688019019e0cdc2d586230136092c19e9046866f020476a82d9009a03441f88ed708ce3b8c1ff8ed10b4e18d419b8920867b39bc00484d302fa01d429a935485b3033c040899101a2134c76a804d07fe3b441a8834f19523b6c16c8ee30c6a47ec2d585350c3607cc15592be85b3013406883f11dae0f4c76a813924f1034606780811daa013486d85a90b5a3b4414782d906a20d3c6548edb0c6a0344198d141159903460408ed5079e3b5c02680cf0b52436c76882d9069e3b6c31a8ee308ce034476742d99cde020486d8ed10032033c02685ad03be16a431383cf1dae3b544c8846708d23b8c70886351db613f4371817d030a43d465441dd823612ba068ce1104d20fca067c04d019e2a0c76b40cf819e100c04082fd1da2175c2698ed5009a3b3c0688ee103ba119c2348ee31c220b641e183d3066218d41908337869e3b6a198c5af0c36188c0ef8649049616f453a81da8643013473785a30c6a293c76d8ca9030a470216cc4d31daa07742338ee301a23b8406784030bae0b8402681390ee2417c3eb90490b7a13f43248e7b1db5077606784031cde020417e8ed10032134c76a804d078e26444bd876f05da0d3c82289b71db6168429a817d028e055401888410042305a068c0cf080639bc04082fd1da2006476a82e1009a04e42f08ed901a20f1c4bd877920c20c6c8768ed328160c42068c04d0bc23b6406785c51cde020417e8ed109a63b5409c846708d23b8c708861b0c6a16842d18edb09fa4ca45278ca8819f39bc04082fd1da2006476a804d02720f441898ed71da6033c77085e11db20c6c4bd896b06620cbc9d340cf8272103c4e28977131e0bb419790b4810301347378139068e0c841e88ed705c602040ee833d1dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c98b511586360c2494d8749000244525a6c50308ce2d329b9ca8120cd4dbe16e936785f64d86817879ea6af14049aac46914794d362808682a68f4d9c03353398706443a6b9d3711ae54cd695b9310a6670e0456c532985ba0d1c834532789f2133a992c4fb099d4c762088a6aa62b05f4861531387a641a2982c1df204d4c061e98f18a5fb10449544a95952a1d5a5a9c50316a54bbe0aa819914214b7e1e9920ca5b71ba43d446a380ca1a8c3404aa1807613f455052d78d3219e2969c4032551284616f8a11029d4b061c28a2f8a02512a508d0110cf928065178a01003e284295ec00f04394aa617192a8a577417c82352b987a628fa95bd01b0f414ace00c8148a55349fc1e3527985be49e2899d03f226540c61c18a1b20620cfa951c01102b64a7e5d18148a5330f6c96f5295889e4a3611985db245f48bc3f3528382b6053a940c553035549fe0038778a4f3001c96d527786a63fa2934c75b0d01490618480070e9d48e61c18308974740fc37342159746085210ecba30439384e5d18e1281a32e8c068501d97464072892cba3224928865d18a20a4532e8ca345217974648e2901cba326ad47fe5d19282a3e32e8c9d351ab974649028cccba324f13f8e5d18fe2a30b2e8c9ce5135974644d28b6cba3281945a65d193fea2732e8c89c515597464d1a876cba321d9451e5d191f0a0532e8c814513797464ca2895cba326f944a65d192168e732e8c39c50279746409a886cba326dd433e5d19202a1932e8c99c5069974641a281ccba3207142d65d19268a0072e8c8014b0d97462c32858cba324fd292e5d18a4a96572e8c59550a3974642c23d2cba30f4941ee5d191848d072e8c341455f9746157a833cba3216928f65d18a3c8a772e8c29d5049974645b23d1cba30f451f865d187e08cfb2e8c33e4679974619e2340cba30d011a165d186848f532e8c3d45047974641223cfcba30f3d405e5d19016899f2e8c26747a197461e8281fcba320f5001e5d180068d532e8c3544a6b974629aa809cba320253fa65d1903e9f870e1c1864fbf974644da7ddc31d1f3b2e8c8334f1997464e82787c0cd07ee027a783c3f507f60b3275fc45722553ae618d92989c9b115c1e6454b870e152a725c45508b20f3271fc451094a0b3271ec5090a16459a70cc2af017a04aa5bac28f0c852d9625d8669038e14fc8674b49817a04b2589c5d10cc12bde308926683df08840eb81ee900b12e42ff8651100a18ba35bc44b0042138435b809093ff27fc7258ebf1fb527fe4ff8fe908da39324ffc46908ce395a3c6c329091211c6399878d08e10c96182832485ff0c141c5416b82d60bfc3f4485f90ba217c00649f78522063240dc1cf03191c3e1df846e827b11a407140af8e1e2ca406481f9027a02bc1e980a31696077c59a84c9169e00645ba4215843a4ea2057c70f1652032405782148ecf08dc0194215805a03ae1579436815f04f43878b29015e2d8409a8137042608545d180c9166a03ac4ff876707fe38623b3c135026e206440d800d21c600d4596876716b503ae0648135026604dc07589ff013627da075c0c9013a03ac1358295220e05d401940eb8192027409a813705a22d9440c881b01d504f63878b29027a0f4c06480a3013e08d414681f68ee72d243b946d181922ca209ecb6f16961b443878b2903f22d2c0578b6101922d0c0ec871320c20f1409a8133026e04f44fb4a0f87062d6a09ec1f916960764388813d05c6283c091810d16422c5c01b8685002a2cd2507cb2d08d22d6a09dc13b003219f2506ca811f39282e19a8b5a8e1f07e4a2b90cb0e1a1c3c0ef81d916951c3e0fc80af16c2515c86587710e1e0f4c1e18f9d080603da387c0a715ee1ae6157821681ef0c4c5aa40af826a07e45a580f70d721c3c5948b3503d22dbc1f883cd080602bc35d86f11686086c99b8429066e2d9a387c6b901ee2d2c06480a307e22dbc368c1e916691ae60fc8b4b01ee04d409b86b9165203244fd40f783be2d2c1748135026607e4368870f1626026c42886b91652003405d80f701f247345058a0d16ee2b4c3008a0e962707e45a5823503be2c4c35c8b2896272b3c2b246b9826a1ae2387c1df026a032435c8b288da3077c5a582e9026604dc0fc8b2d0da2026404a83cf08be1c3c071881d16251c3e366870f03b11b465a58b2d03be0ba409a813303f238f44288b13243a076438986d101c6117c1e84e3d85d2026c1e784a1243a43aa70cc019169d2c4e01c803d162e408c59043e987d20f3a545c239151502e611c80b88ecf0b84234915486bb0b7c0ae813b00320c6c98c8b131c320c2494d87452036123c822814904ee3c1402a835d06661e82381c1c10e02061a1aec3ab03820d743b38703030d386698c851b1625385e11a92d69c270b8c83d4e07a3f6126c23e40e58fae404480d840f040e451c8d5402b8d3a1d0401580e505f10cde1f883cd27de0cdc21b46b983b21ae40554b65813a028c253812095df103c9994a8b88aa02e2534c01102b62a2c0a4472d840a44a235fc6bf0e5a11a42358fbe8e5b3f0c2368fba8d7f392471f84671c79193e30f8e0f1c12119c703461fa19211b42358eb88b7b3c6470b846d1e15101e2038f131c2a11b47834407880e11ac2338e12880f3c3c70c43f3862210e2190c26f0641095e3918256867b) (ReplayFast.packedGroup 6 0x224443983bf1e263b140ad8c6e888f0024029809f047e07dc141845f01fe07743818447113622742c8888c888f014c0ee82830f8e134c22f8623079e09b416882c700ae130c09980df091a1b5c36d90d70fd623b44f889c10cda111c717860313ea19842d98e23077e273c55f894b044e0a6c16285dd038213642c689e68fd7180471747c792ce25942c889588e07014c04f823f03ee0a0c0ee82d1058e002422f80ff09a6188c1e7809f0c9e101c31f83df113a22043008f8687bf037c09680c9016e02d40b983de8c7f396473084671cd90f7e4b3896512b2256c49988ad077e089c0ae87c683bb014c14784ad03ba4b9c0fb41dd893e00242548053079e12b402b81df090a163c2d1863f0c6e07741ef8703055203fa381d3a1001201d486d82690c9e101c35f87eb0dbe1c0c3718882902b21cc43f814d10f11c0e13e80df12aa25944ac8063088e1c0c0cb47eb8fd621d2371c88d05da221a1efc053093e0f3c25490db0c6e121402b828f095a163c2d1863f03e6027c0ee800904ca03fc35f84070c9e09ac0d993a100ea077c371887511362234440866d088e09c41ef812d016a02dc43f88910ba2089c14d83bf0b722e7458546e38dc61fae47088eb11ae111c246870387be1b5a371c6e301be1b7e64a81851c4d0f7e86b82dd07be1b7a371c27d12aa25944ac8063088e065c36b86d921ae0f7c45681d312c2146c38143df846205742ef41dd91ce27744db8991112a09f42238063032e1b5c3be83df05da25ea06ec05900b6236a02bc0dd00ae12a4256863f19a903761458053217a0b5411f92850319015e145805301ba117c02b81dd06a9015e14584c100ae4bdc030c36d0319015e03081330f22014c14585a9048212ac04f834701ba163c02b817d03be130c260848509a60b2c0d981c9039e1fac1b69127102a205c01884f101b217dc9248ce91382279c371866f07660e54347855b0b8a273a674ca770db21b6c349880102f217ec3008265115a25844a983b30042024a40bc84b14ee1b6c40081790bf61804132882e8dc724544f384d30aba26bc81a937100f2150c6908d5f00321b8a40ac58f0fb2232c42589e7130a00c4278802109be31c23f5c1cf0b1e064428787d913ce212c4658985006213c401084df177901863c884ab01ba117c2c7828b09821fac287836d2182063416580608fd712ac3c88899113a19ac029888d013e03742c784c1090a4bdc0e481cf103a21e409b83b30d1e224444180b990e6207444c802109be00c42788c230172053443f479183a214ac97b40dd81ba1e44255849d11291e46145835502360d5a06ec28b0b1e040406e89df093a0d5c1aac4d30fd6064206ec10100ae0a2c00487d914ee143c36c86db03224bdc349880106ae0b2c0e88179093a21044ec85fb146a099403b80ff025d015e145848509a6012c8608191031a143c16581b305aa07240e881f70b1e18fc29784ab093a018402b89d913be210448582810f9a0ecc31980db0ffe098c3e292250ad614e42a0866313c1015e145804b21820644287818d059607240e882d503ee163c31f84d30a5e12ac24e80610266014c04f87470b5205f40ef84c1090a002402b87cd11962704425891513ce0ecc33780dd129605341aa80ff04ca186c3479077139d1a3e25883bf087a1a3c3c843558e8e134c1319225080d037605a925880af1d1c26980db01be098c417922500ae0372030c895113a21cc44c8817248a1ffc3e28af11105014e26984a3094a01841aa804b00a6064414587eb8a5e187e0e8818c86ab0d543f540dd81be037430f8815204d0d5625384a30a1e0d5466ac35703211fae25384a50946134c00487eb0a6a14bc14581d100e20632650c4b314f30e843c648178bf6180413288808fd7129c2518cbf06af0024038406189863c1a029c0530946236c1aa84d3094a14d475d84d3094a128c29a835500a6236c75484a710ea018424d88e707a6077c2428f091f463ef41ab814b0dce1b9483087110f560ff47fe83eb01322ab47fb88550b3a1bd425883c286ab129c0298875094a23b4140866b0936239c25188db001201d426183fd1e0e0fac04c88550d2a1fac1aa8ca08fd70d3c65a435599da33546748ccd256a0d5422187ea8d2b0d6c1a98f3280a7002425384a300ea126c25283d303be130c24283fd1e0e0fac04c869527ee29e4029806300be06140268e891d0e205c27e91ff22de3a1253ccc9b04fa013465c8cbb196a32cc661834f14524ad4431815902b6110c53c469589a614d400480750d2a221c9ffccbf1d873d5c75dc3511e713aa675483511d751a562698535001201d40ef827d27fe32fc031899110c61a547618ebb08d2119c9d581068d2b018c13e804d1eae3ce47b18a2908d205640ad895108861a529ffc99927f7018c65f53f98c023df29fbc89d0a3a221a9f9c48d020e235c06d90e5855243929f3cc2318ee081c6244b3389b202bc5808b3302c62bfa9f0c23109ba17729eac1c701214f46005800921314f0e102907fa01641fc05953bd9ffa07a475d53b998ea303c0f48c48a6cb142c9b253b3876a0bf29d8c2fd076a13329d6c3cd23d60f429d4c2e9216d4e9e2338682a74340dca0984fd1ebd4e7642b87b112254e261c1920c85eb0c6c17a4b53807e0e0c5a9537f829e417682e830c92db25ac4b684d6a6fb)) (q (ReplayFast.packedGroup 6 0x111c02f849d058a002407f87471c5e267424281970dae09fc1ef858f0c5e200c004844700be127416280ff0bfa38bc33581df009a2ddc7978e9504a200540bf8158933b1fac4ae4813912a016442046d783ba111c44e81970bfa016442545fd8012111c02f849d058a03fc3a381dd00a60f7c2d485fd113a27044b389df01be388c36b83bf0c06273c4fa85c524cd17f62fe844700be127416287471102225430086d70fd751347b546d78012111c02f849d058a03fc717463f9c42119c71145fd8c7e0024223805f093a0b1407f819703ba014c1ef858f09861f6428785190bfa18042ff89d90dae27822fec009088e017c24e82c501fe077402983df098625744b085fd12d21b5e8039267056e51443318b870a9e021a31fc19704fe0f7c2c7848527491236004806e832f017c24e844707be163c0ee805711da12340cb44af933a05e2246c05703ba23b422388750502017c24e88e707be163c24285fb02f2200436d93f2832f065c46b82c5850645020cbc8e710ea18040bc92351001017e0ee805700a6134c86d853500be236c0cb87eb1d85094e7c883511f45065e02b81dd00be111c02988db09a614d4004807521b6060202fc4d300ae077429a8009088e01d402990db00be22744cc80630303336465f405f8dae134c02b81dd0a6a0024223807507be163c0ef848504fe2e844438955032e06043198cbf1efa200c02f813304fe19ac0268e8d1e4e05fc1298159a0d605640fd8a988303065c36b8ba1088e221c242805303ba0f7c004805700ea134c29a881304fe19ac2d4863f12aa331c5ce88870266013464d8cb30302095408486db24ce0b142e381fb126d065e5d08447110e121402981dd07be163c004805700ea134c29a84af04fe436c2fd847308ee05e440086db18de12340cb4c6f8c7e32fa5d0c51d00a60774223800900ae01d426988178a6a436c9ff481389a618743ef851d1efa204c9fd88a0902714742ff93fb11011f7e4aa899b0bfe3df466381851d291b5e0ee844700a612bc36b80fb04d11b5e14181dd00a6111c257847723a518fe06e8834891b06147448e871d064614700444783ba014c02b81df09a60a3425584a10222046c223826304d20aac30d444789a614d486d8623088e257446b895519da12347618ceb08da33fa223c3cf09a614d486d844711da205c31f444789a614d49d083cf21b61b5c31f84471d861f1e9fc89908daf0f3c86d881311ce193c5d086be87bf077402b8053090a134c1ef828d09561284088811b012a07dc29a83cf0592087c120823d04c6188c36b88ed11ce215447088d711d6228c203864f0c02112413a859102ba1f7a36bc4d30c460f3c86d87c70c7e205c36b84470ffa3b0c362898d1322218c45984070c9e11240ad80c6902f26644ef8ec3030a193a31fccbf198e18fc4cc89df18de1afa31fc51d0c7d1f1e86d895519da1f1c7618cfa8daf09c440b84471d8618c431fc6011321111e0c2851d0c9e26421efc1dd00ae014c26184850012134c04f823f03ee0b1c168826d0506111c09983df0c46187424e80750a6a18fc47689c11332259c03186d7032e146c36d89e70b12154432b8915043206d414e894b009a2c6465981fb058918fe02b84d300a6027c11f81f7050607741ef8623093a111c31f88010db629dc585c0dd08eb11d4412463f89a6015c0ee8053013e08fc0fb828307be188c24e85350c3a17ec22382d1098613043cd81791616236c47085170b2223a4475863f0b112c2e26184c10a3a14644c689950b2216244cb863f8cae17d21efc44707be014c0ee80570c7e422c89390db06ce277c473884100b2205e65f8b0b198d18fe22383df00a6027c11f81f705060b4416381dd00ae002431f849d13be03fc473895d108201640df812d019202d40b9894311820a6c11187bc8c7f111c0ee8057001201d431f881719d2018c0c289991d2218a474a4ce999d2331a676c9670a3a2552674cb0b1332336665a8c6f869e32e25cec25319652c2e3148cc2902f18fc02b81dd001201d402988db11da23843f5881705da236240bccd90c5233723f5c69511b518fe269805703ba14d4029863f11b6238446c82ed1e7118fe269805703ba14d40048075088e32fc02c847580c620d2223c3df00a6027c11f81f70506077402b800909a621d444a888d1102127484580750a6a221c9fb86d7088e123423a863e8daf422c239863f9d8633ec66b83db19e1123636f8e0a888f221c7618cff04aa333a1efc053013e08fc0fb828304da0b4416381dd00ae121400484d308be0f3c257862301fe111c28783670d7e0f7c43a889d110219ac3008631100604b406480b502e621fc439881d05364f121efc05308be0f3c269823f03ee0a0c0ee86230982101c32780570a62143c16882c7091a18fc1ef92f10bea04b42b880b7016a4f2a31fc63f07b6388a246c9c112b2123430093aa888f0024029809f047e07dc141845f01fe134c0ee862305a20b1c22386d70fd6270438189588fd7130411f85f509a607dc14181dd08be188c02983cf0fd6259c06f8e231c5e0efc30189cf0b8a27d23f5c23f09a607dc14181dd08be188c02983cf05a20b1c381812d019202dc0b9895b115a0efc327840702b630d2381c0df0fd51b5e004845f01fe134c31183cf013e227444688810c0204b406480b702e6) (q (ReplayFast.packedGroup 6 0x14047c085031f1226dc675c05319d30c44666c38d059926de80789b721ba3cfc1ed8f850c6a16a4229831298df2a9c7b484fd1ef614047c082e100a60cd419d832f1e9e462416683131e5a3a4c026840308a210945bb813f1b892a9e2808f811d260f3c1e88451154e100c6378335067633345358f4e999b3cb402680530856086c6e282cd040a0e3449c4c6f87a23cb40268c6f1e9e10ac10d8dc5040a250a637d0891e7e0b84637832b06723a4c1e78aa7262531be2818f8907a20f3c22884fd1ef614047c0805309a62ba44d2918f059a0bf42b98f3f0a5e0c6c31a91771ee50cbe74984fd1ef62ddc79682df28d63714197803f008235145d0c1231c590cbe74984fd1ef62ba45bb82df000e29ac3bc87610e860cbc1e2833f07a60bb486e8f3e865f3a4c27e8f7b065e0efc51f8f3f173b0bf41b08b879e0e43725bbc015003233145318f3e95d3013427e8f7b1d260c243a2902f15d23da45c3832f06762a747828f3f002a298c6624ae996ee0c243a784fd1ef63a4c1e78ae907a62a9c199803b06764a6c662899106d63cfa5bbc04d06121d243ad85031f123a4c22f8b871ed211e471680411e0a2a9c5bb4b8786121d2c82f87490eb61d1481784fd1ef63a4c1e283d316ee0ccc01d8a9d198a3cfc1b590da96ef3a4c026833f1e0a0d1c00c8b23a1b63cfa574ce9305be0f3c0038aa780320fbc79f49f585c22caa40bc15b0022284240ac3ad092a023c31887f90d5d204e1da80728f7b27c44e08595125d1d1e1dc84ec8e07035404f462182ee090c5744601895218046038c09063612b2300c4a902c639cc19184ad930613744be44a9918a232426d88ae894f00bc437886110a6138460783fd804220620acc159210616aa0acc4f3109627c44c288cb00421384607411d935a0c144c1405f9c3204ba029c3fd09a6014c25284a3023a056429a8009094e01d402f888710ea4fdc65283fb1d510ff62698053094a128c08e81590a6a017c1fe80dd1d0e3a341a9883487fb017c00480530946129c08e815900ea326a1f5c9690a8e23da08ec05307d6047212fd267056e10b409641598012014c25384a509460a140388354823b134c0048053094e129424d805f01fe188c0ac895d07fa3a0412a8e0080a7014c12f80530b5e017c2698e910f7a0294088811d09561284700835521b60f3c29a8e831d0e39fc74443fd9d424f5c707418b80e206420acc00909a603fc311864e80bf017c0c581590a1e014c25484a50e8e248486d819111a6061466c405f8316014c1fe805f12410ff6029818b125e056428785170a3a24ac46981d10322063c14882850e06126c3de418b8316056402981e9095a188430083fd0b5e1ef43c78cc287fb188430084ad031607940f48159098612141e984a71e0e0ff41f58f3d1ece00641a78b2327a626645538886895b014c256818b03d2014c9f58f5a8f7b014c965462180a612b6252825f895a02920c5cf2102b2014c0c586011242097c1a988d3196614743a3892e8c03014c02fc4ab00bd097e287819100a624843a3892f0a2e24ac0e8818f05220a14310891d10fa24bc00484d3125203fc31180df0c0238e20c5c15904be062c659878f8a1e06141a991c08317097c0c58747801212b4038425f8952062e0ac8053031616bc052811b0956436c12f91b51f1a0d6c666425f933226342cb8f2a83d700648c8418b87a605642618f211e0e13f493e8f1c82b3014c261800909a605643a384a3094a129c24d83fd1e0e0fac04e87bd03d23c9c7908f1d1e4614bc29a81d1031611a470d80ff00e217f20c5c4d30a6a14bc0e881eb03d2013444a89df1322164c1a889dd19661e3c123818b118242cc0ab825e8f7b3d6c79e8f6710263e1c233899106a21ef2409c4d31ef214d429781d10c460d5c2fe47bd912a1f644ef474782b2014c26980a50236047425584ad06aa16bc29a8f2703d23de20acc05309a60564052811b023a12ac2568355102e24820acc0530012134c25184a5094e126c490887d0e060564469853500ea4fea381c92910fa24bc00484d3123a188c07f870282b3134c14291410c360aac0ac46d7839e17f6142818c8a5314ac0c84447852614a41efc1d1031d056613180db02b10b161d083290711097e14c87bc83bb07240d54197850a03fa0acc053124224bc14084850bf6097c563879b11a620041aa86db0096042202fc4a30149015e46587cd10e5014e0cb805f0e8e111c02b800900a601bc65d4053832e134c0ee844700ae002416280530a6201bc65f4053858a0b8c0cb805f09a60f7c0ac92250506077402985a90482127430d82ab04d6098c125844700ae077c86c8cbf196615d40ed8cb919821c442809046858b017c029850f058a43741b942c5888e015c246419780a6111c0ee83df0b52090402f84d302b24894141849d0c360aac13582630496065c3a3805703be027c05f85a9009a0b147408e8905c6076c3868713219617f41028d9d0246032468f92bd180517f605f80ab1b3a02dc05a893f12860efc49e42c5809a036c00a8185058a3c9c7b182e303b61c3438990cb043a34fc09191c51b7d0b16269861b0b1e14c42ba81cd03a64f7c2e3881500b21f344254159832e017c24e84470bfa1b5c0ac82c50c02204a4cec5750ab90b162238197058a17f44408059105d1b7e36f8e0082b3) (ReplayFast.packedGroup 6 0xb54365881910ca0e9c31988631d3a21540c6806d01393a7612386cb10320914429824110b208ec42d8db10bca17bc0a0831110c200847848e9c8c67091c12288530482216411d885b0b1e18cc401c5a1014518ce40c81c3026e087c16782d510e219ac13d8495200221540c7818d0a1e012c31987ff10061a4c835808f054201dc8748856a0030d1c00484d302fa050402e851d00e614d465247df91b61f7c4cc4ffd928624a40eb895c9817057460546cb89921b2a7fbcc43063631127dec15d18360c6c60e4ec598124cbc6034c059d8a3012365cdb10bca17bc2f88245048208ec123821f059e0b5416486cb1f47014c1664f9184aa3102365c0a307e20274188858f073e10c405e86cb031a04345a44e19803a008c41846cb862238647c8891f0a2a1b2a7c8c3111f2224d446c897710620504054801d17b13e462268023018e1b0c38c86cb1cfe050413b81f08d97008c6048c1d02ba1b2a70cc311115222bc7508e191bc93dee74e8b711d893c4e13781ee92e71124226897296e32dc418f83231f153a766028e99063e3a72782cf0511ae24cc4a9814100463014784cc15040e3002782cf051d76008c0eb88d902824cb2782cc03028223540eb8ec5983205746244ebb9156008c49a4ea1915602a445e4e7f91be0c144714e199cfe0c1445a8e1911bd39fe45e88e31c33008c0a08bd89bcb374c6f2832317c1382e4418891060a22226d8c245048e00ca6d4cda91b62103c6d54c6f90a6053442b4ba188224002273d26b0ab10df695b8308865f0b843d0901b23fe0cb4184413b8276351401f837d06f63a4c19782e125aa3cfc17e813f868e1e8a09dc13b06263d3c1be837b065e014c27382cd076a0edc17e8f3f027e3da41e883cd07e2117c1e99177222a3dca09fce9306fa014c27382cd076a0bf409f8f3e89cf04ec26392a51ed2382c749813f803204ec1898f4f065e44ac7f18ba11b8904ee1be8f2d009a0cbc1708e1918de3d3c09d8d4509ce3714102817a827731bc7a784031e5a3a4c02682e1007e04ec263900f084a13346e28f3f003204fa09dc04d007e31bc7a7837d1c323a4c170805319d60b347c083b5240a0bf4808813b1e7d31be1be8e1908060dec7968e93065e0c0c1868745208a31bc6a283972216131c1da845f08620bf45418f3f1f0a07a49594e199d260134029815502ba3dcc27984f108a60edc1664c6f86fa0dec0268403061a1d3c3468f2d1d260b840a882051b8a048c05b8e2d005e010461f8011000d205e06682cc89cf014c189842527750df61888f4f06fa0e0440b896f09ce46b461f44e7863a0c7c79f8f7321ba3c1c17e83f509920ee48bb437d86223d3c749832f06fa0e0c01f84e7080644fc1a382fd1e7e2e1e00c8a6a89cf0c447a7837d0706205c4b78f8109ce02f402980cd14320b3461f831d063e3cfc7b984c916ef15dc8bb44e7902e3a4c02682af016a086411b88b50066139a40bcf2d009a086c6e282051271139e0ad8c3e86fb35147c08e59034e06641888f4f00a6134c5c3837d059a205c330855909ce3cfc86e84cd07c22dda273c04d065e0b8473f84e6902f386463744e79d260bac02680530ac6205c1a3836f153a15c439d8f730f3a057427348179d260064026800909a625b41a8834f198a3dec039857102fa41f47b9437d86223d3c1be8f811cb2069c0d2819909a63a8479f8ebb102e15cc1dc8f7b069e25b240bc04d1d260eec1a38a9d0e7640440a78a3102aa205a75dcf81009a3cb45b9830506360c749e18f73187e37142bb84f1005e05c405a80b704d624fc41e89c904da07fc0fd81c721193a86263804d1e9e3a4c86e82fd06c60d841dc8cc503223dec00a818511b241f41828f7311c645dc1f68430970f351472c819906223d3c749896f106e2e1c7508f3f05fa0d8c1b08cc503223dec0c288de9d430ec47c0831b063a3dcc2bb89a9038e2ac25c3c96f009a0c447a7832f05c22e1c79f8e7f863a2a2461f4e598012021a70cc053059a0c447968e9305c2100c2668f3f003233b47b4843928a62e82676c4510842479c0964c6f80a60b349528b779e5a01347b48b7718de0104716812304363714102893e98df3a4c19782e125aa4dcc79f4b779ed20c447a78053060a10446e2812308fa38b4574c46912f52a9e49f83051269205e2788f72865f01342808f81154e3a4c27e8f7b16ee205c197845f0a063e2402984d315d20b342b985590aba183c0cc852f0a620d1c1b6817d198a41f401d8f73067e50ec3ac4ae986223d3c676896e954f205c27e8f7b0a023e042818f89154e2ba46378ced898e33b4705cb871e7d33b618d831d1ee630fca3c845b005d31be02984d3059a15cc1da852f05fa18d479f917728cd2a9e74984fd1ef62ddc2808f811e5a01341708f4f062633ac1c9840308a210946a28dc5007e04fa40bc37b102e0c447a749b78c1e14ba40bc33906560dec19784fd1ef614047c085031f123cb474982e100a60e0c6a28b77102e3da4a358dc5024611f240bce9316ee0134269867d202226dc26285730aba06640a7881702aa00c461f49b79d262ddc4db83d307c241a479f49b79d262ddc1e690dd0806114c79f927928f2519a197c4fd1ef62a9c7b48c6f136e3d3c197833919d933fe11a80a299db3cb4749897b16ee0c147f949b798de2a9c7b484fd1ef6)))) (q (q (ReplayFast.packedGroup 6 0x494c5ba829501492946085805914a14c4e32b850b0ab50846111814d04210bfe1d182fe8d6704d424986b282d713740b593e0a5e32bc401084df26b14b9e12181728eef0e943bb410989320a0408452d5803e089422680c4a5970ad433052138a5e484c29952c989da13c4122914f06254ab617482e5255a029295ec66f0cd627a25efc3b117bd28ee8318a3b227d41a600b803b20d10eae3348541075643ca516c133093228b43cd50d1888a0bb486852b5845a177a942c5a10bf11fb602d87eca4fb0b4416386630c7a162293cc5ed05991e0e1df84b10f0549ae123845b01b148d61548130a45b02d40965207808641541488070a38b116c12385f4a36b16ec328517d875615aa17fc4b705fd45be09a844f0f3145062e2914ea27f0ecc9ea51279d0a3d240c28cb69dd70ed41668eeb06e20f84298850908f5445622a82cc9dd70ed41ba4981876226025efc44d130308ac4c046918d2218ba597c19f1a8d2ac62338a3c950f15c454340b1841a105c05846c38026005c5d945eba40e411a100c5bb120d07c6120823b03e2246c123885b040217ac0298245043e0b3c16a80331d7e0b341cf83b709e23baa0f8c2010bd607c40298245048208ec12386c3059a0e7c1db83b5165e00cc27882fd07fa2f7c415892b1562137c48f4ab18386308c558814d11e52f7e602805317be08140518c15080210b405e50b390b221b443084df2771313e6d68c0497d7313c8be8bea837b07140de88e8a0fb23fc4d4854113653e8e7cc81d707d53c564d28ffd1f31313e6d6820d189d3c1649c814d11fd31be637885a840308047824ebb880e056c32745f38aa206aa2f4c2071b3d080675d82470482091401985e910b2247c22689230476246c263839f0bd607c410f82d5059220ac78a81c321d206ac03b853918d202442f98c050d5a1ac435a85b3219a1b143e480c5200a080449590950aa224c278ac82b124600244798087029a01e45e24ab185aa0b2487481ab00ee14e45584ebb848e0ff42f54c698aee13c21fece1907fa2182397c72f10ad300678a81691cf12dde75d885a8e5f008c47c45e98bd607c41648bdf16ee31a42f4866520fa05343974b7783e22f7c2f58b7718024ee25bbc4c703e217a45bb472f8bd607c411d82d505921cbc7d1891917b206aa845c945140a20b283ec23b0e5e253283bc4d30aee15725efcbdf18313e8e4a682cf059230145ef81d7029a08144b48919182a098c09190e88e5f07c42f5872f18d34ee46028bdf180305746014bdf985207a4600472f8cd207c42f5823b048e087c16a82c909b22f640d58be917be23fc49c8865054206dc0a68135183230a40f3872e97bf19a42f581f100a608ec12382cf0a8e14fc42b88f5121e0a8c2be882711f2191c226891504f648b25ecc4d30aee15622f5c1f1048a090412382d5059222a483b85eb17b217cc5ef88b518d22ddc01981ab0cca2294467854717d3304c5f48c4a98d32f647d14bdf97b217ac12281f1165e3e8a5ecd0770482091445481f10476091c229803317b12cbe26383b709e217ca2f5d077048a091c429821f059e0b542f58bdf1f460edc1da839f005a208445788c504ce11340e38b2e97d307a463e4bdf848a22d42f585e920ee090445481f100a608ec12382d5059200b49dc80a317b2171483e82cd077222cc17e8311115e10047628ff7079207a4460832918d12f6642980bd1d422f645ef81e917d141f64628821116a002426988cf0ab214fc0d588a5010e01e49648d20a0ef09141238f098c66214a782c6c31f4537f610386cb9b92103c6e646c384823afa2f2cdcf1b4a07a46fe41f1848a091c0f888530bca18ce41085ef803e22ba2f2c245048e07c442985f100a60b341cf85e5089a22ba2f2c1f1048a208412388530d9636c410f82cf05aa0edc1da88c5038e2cbc133c8b3118a208400484d300e6228c299805d0a362efa0f8c2670d9636c42f285ef0be2163c02984d3048a090411d8247043e0b3c16a82c90d863e8c1db83b50c6607c4051809d0b420fc42978431031e4eec09780ed1e093bae70c882d126a25140e1844d09be303c0a088d5165f2cbc56d41f19c3230141da82fd076e0c4c05e8719182a079409880851b5a24fc4a288f5088615040f84dad841208146154c15982a2f924b9c97327ce30565ec815d17b525ce74e89731b362c0e0b48dac92e7056c77546c380a6246c42c82cd076e386448f89731255099e3658db10bca17bc2f88245048208ec123821f0592099c7d183b70c661b0c70c891f125625cc48d46c38592087c123823b048209142f885ef0bca36c43658267076e18cc70c86c319d619944c489eb129a25ce26f93e68d8717bc6d882c9043e091c11d8241048a17c42f286cb04ce18cc70c8c05076a0bf438c81e50d8626244a68fbd27cd1c6660a8c011d8a081c49a46338d960ed41cf82470c66218a361c5e50592199429c86cb172e0ed417e83b71b6217bc2c7823b043e07c42f285f1088611344b9897707e210c20f8ce19018e1b0c36387190f8a07c45818935200a2512581ce1927ce3ef40ae883111f22c0c150922c84cf014c45588531152233c09a9103172e19941c683b7076a229441088af118a0bf415081b9089a007c762866f27ce3fdc0f282669dd7058c1038ec89d3b4cb40ad81691dd51b2e1208247059e) (q (ReplayFast.packedGroup 6 0x7da257c4af02111a8e22994788cff131c219467b9736444c8a243cb807628f217ac2f5079e1a8c33d83cb0cfe108426283b9166a142431a942506da16a4298861d21824f6ca1f94348d470bd48f38bef079e30cc020847308be0d1c201841f28122d3c61d8381168519ee17a83cf23ce2fbc619804108be0d1c7f48a3d187213dc280867b0d46108433fc67f17b91a8e1a3840305ea0f3c22f8c3323ce2fbc020903122f230bc262836d07722edc00b86a305ed19fe17a867e8cf70bd43a0867b0cfe2f7233dc2f5079e30cc8f38bef0082117c1a38a3d0a0230ec27b82e90842131459483b9186e19ec3b942f598660f2454183ef185e0f4c1a3840316ce30dc17a8b6f17562cb25b3c3ef185e0f4c1a3840316ce30ec280838117560bec00087a296cf0fbc61783c9231e128c22883d3068e2d3c5b34bab8e762dce80d915c96df0ba418d877296cf2ca43a08a3f18052d3e8c3917296530b7c26794330ae245da351cc3b0cf60f241f78c2f063650a44ec8a3b108119ee1e79179185e0c6c61b9177180619ec3518531166919fe1e7845f068e100c61991e717de0104239867f05c245e46178b43070230ec5949145186e50a40268c03185a006459a878702a52ca66199179185e1d3ca178b28968744f419f467f868e117c201837b28120cfc20e87590cfe30c259ad179185e479c5f78c3908be30cc0209433069e28f2594d1e716512cb62858c3a9653400c5f74b219862300c0268c3702ee057418d88ae960b05749a14add85d228ca528c2e30f3d283e2848e7a94170b8c99a481f85be133a3b9c4d70da313640268c0302ee057445746198e9a43b230ac2d5229e45440e984f287cf0f9c16643e3837e29421e5c6d108f22fbc30a83cb0b5e300c00c8c2d03be092c40f8c328797300c33d86190c2a30cc1e483e307961dcc86183b90a61207e02082e126a11dce61c83d303d61d04a1982e1099d1a8e8bc8c2f0c6a30e48f38bef1506117c6198041203919ee351867b0da345e461746a3a2f230bc9e18bef07e230cc020817d00320b7498285ae8cf705f4313863518724f0c5418bef08be30cc0209433069e19ec1a140f78c4e417c388850b0cae04e430e845f04962b741e240ad886a0c4a035c06b004e03da035c06b0ee62d3a035c6a3004e2d543b78b6108562ca42148b73080604d40358b05015a1aec3788b43041a054434bc155006101ae16e802716aa1dbc5b0842b1652100c505802716aa1dbc5b0842b003610740358bab16424eec5ad803b0d2e2c5a035c02706222d52013c06b0ee62d3c01386a380322cd2013ca0f004e207c5904027804e2c145a186a3162e00bc057876f16c20ba409b9023105a2d2c10286d0941f009c5828b4316b61a8c58b837b07062c8481a92ef0061009e3b98b4f05be04d409b8013063a009a505c135286d1a8e3b98b4f002e0b7c09981370d462d6a40fc2df026e4d4a013d2d7004d1dce3b7917916c11dbe09a876f16522cb4a2b8b55015a432c3b886bb0e960b8c98883c71416411a3b7c135026e1dcc59a876f00222c1406488188edf207c5a78b2d16862d2c59a84c921ba2dbc1e981e907861dbc8228797029216740aa815d0bae13cc5b34773903e2d3c172800d165a1dcc01a8b2d28ae2d5440f8b4f05ca44145078b20827b04cc09e4a0f941e427609b807d213a0c329d3c503274d2cb640f8b4f026a04dc5a18b35165a2c14008815b004a1a6c37084c916de05240f48b4a965b515c5aa84111652100ca264773965a2d6c0208772a8af207c9ff8b4e8ee704cc23487731445513e2818383274d207e5a1944f160a004c1718135026e2cd40ad80250d361a6439d867d0e8a207c5aa831d263e2a741968b5a903f207c594945724922dcaa2bd44f160a004c09a8137166a056c012869d0de6515c0a8406b80d62d6aa2bc2071695513e40f91ad165151360578a18903f207c59a54378cfa432c056481f96b600641718135168601ac33e90cb286d01ae0998137006a010401d8b2d162e0434037881f103a01ac03846a386a21a8aa1bc0ab040a2d2a5d5c03f16b52e7e2078b9f061a48342ca8baaa86713f461c54318aee4c4aa17c01918050df618d837c85e70bcc3d2542b808601baa14c2e9213141be235846d1ea52d667a48f431e8a387c7a6906f1e612c9e2808b2716b1509e2638396a83b1d7c8484b59807e14045ac5353a6a619f2a0cc26f03ae2b24391825aa827116426384c121ba0dc2a06c2250152030aa05c1bf0932294270bc2831c2d2a3e33583a1151d50261da82cca80f0b8c33e540588520c4a0f1c6bb0e22078aa01c45728b949fe93f83c2a5c70b1c16881a8a2e313ec82387f125c517c62f883f722e14ffe18993b10621403e80790dc96d70d6c5b550e78396439c0b9510f870a14041a8910ea74b140c2368a3ca37b4e940a7511d863e46f488e52eba5d600a29fcc1f1042617429f9c2fd21ba0ed47834bfb8192017a5f6cbed03d22fea9f5c6e725654bd697a80a294f705741038a7b256532461a78c90a7ab48d407f53d385a20b540fb4083863a056c041473989fa0d3c39c53cb87021f82636c15d2565303660681e918d94a461f79290a78b0fbc8f353c387e2479a8f6d1ed013d4eae22a809ea74b01e40145359856e04b28dac4b923694cbe05a8130a65b074c11b826aa4a7) (ReplayFast.packedGroup 6 0x14242978167284a143c2c784850c46187491294090b8a171c87584d7061e036c00480870c5627244838977134220f445e854309be01e46c0462b8012021c93280bd012a015c24887cd138226bc48a884b13ce10f424984b7112d124644c8e0b110621e4444854309be3faa242c4850c6a142429782ab0596059ca12828b0c6a16a4284850f0b1e135c13180db23ce12443e68b470b8a03b4448449180a618d44e79161168d121615581cf039218d42d485e30a1214bc0b3850f0b1e17ec24286910c2e135c02982cd076a12444e089af122a212c4ef89e7087a12dc24388968923036c3e68839087a124431587fd0ffe1df43e283dd077e27644bd8af1118120e6076888c9067250c49e87f7890e1a3a348c63523ce14245a3852e8c571244315448590660aaa0b3d425055618d42d4824105d2059c24286910fed20ce1658eb69047130426383708fef1424311861d08fa1304261849d0bee14bc32b81d10b151a46155816705523ada242c635284a16a412082ab051612140e8826b0552121431a857128a21424a1a861c895704dc21f8aca890b13c415586350a1214bc2d485ed284a0ad61b690c082cf5094155828b0c6a16a412085090d2214bc0b38823056a12ac27884848fb327a451d884c89570adc16942b5856a0012242c6350b52509412082ab05161424348852f02ce208c17382e505d24c8c2c782b7257e0dc426084ab0062027c24285f724d602d484b448585ce00c495e83950fb2002c28785fb010e20cc242899f116e26ac2488af1229a18aa242c3a305ca143c2fd82b7257e12141b88909095610fc25b8a2d10f512161d182e50016143c2fd92bf04d60dc40d9848508ee12ac3158665111e4f543fb85b30b8e251c46380a70e3a0a84108482385ca142431a861d141e098424e92bf06e1059e31a85090b52509412082ab05161a4429782e90b1e2d1c284852f06ca0ed4263839f09864af4174828b0482143c8b0816705a6001413584f1006215740d985f70b8e1f6441988231276240445b8839135620a6111814d25e1208e2fd88230c2e211c4478909120a243444f8828908f26ec42389cb13b6227e24881370d1d223e2a1856b1cf61f0446187f9248920ce4bc897512e223ec419897f096e10f444f4823911e22fc46388bb114e208c21f84b7113f124444bc5431411223e17282e7167639ec580888f121224144148911087e12dc24884df13d9223e2a18963128e26ec4e58275053a088c2488877a0d612fa3ecc98713d226c448b88cd0a8639ea0b3c2410cb2059a348c5090c6a074416d826b0c46187432d865908ee1a44263857d0bed1a4693c858a855718d428490c30a620ee4155800b05ca0ba43488623244a0dc423e80ef00dd1a4686182ab05d22d1c15b85090c6a14c482d85a907720b9c991800b284a0904287858f0bf60a0c30b826b0aea074c0e69435010e178c09782cd01b603b424287d911de225c4478877113e22141df844504fe1a42477c7cd130e26c447788cd109a0e9c472c02107c51f6647289d1107e1f644494b478a1218d430e8a0f093a2d1a9adc1cd010d4c8e2299323141e1714218535588a610ca09dc13b1eb94c46209820d127d1f6602c87d88557430c1558a0f093a18d4284861d26220ef429883b9285e16a2155d0c30a1218d429883b90b52509412082ab093a4d52155d0c30a1218d429883b9048247ec14182ab04d615d49ef85e326694c4686185090c6a14c41dc85a9284a090426b80532622283c8fd82ab050609ac2ba82cd0bc64f7a988c50909ae014c9888403079a430c31a8531077216a49ad861d285f50bc9a95433882e3d12a17c0f5059a116c04f535b8a12430c31a8531077216a4a12824126ab0b342f685e326aa196c2ba81f504d54d56a23858aa6a7127423e5351874628b2988d0c30a1218d429883b9262210ec99ac2cd00a6135a991c49d05994c4686185090c6a14c41dc85a90b1e17ec991849d059a114c9885323a84a07d428486350a6216a4120858f0bf6283c8fd82ab04d615d433285c52623135c4da89cf11c609fc2488690a61f0a0c857530580464bbe4fe8c5702ba306a917d23d089e48ba95bc38709fe4adc186451fa8a2147c91b420b8702082c8ae52d785ba49028e5d43d23952e4e2e38b92a3bf0d1c0209354a3af137c9ad518f807644f61a887a2a1e717849f490d18ba2196410b5031821a43620b3c1670bed18de31a863706e91bbe1c39205033e1bbc3dd85489bcb0b7c5954a73a61e021a080c6a1205e01a417d810123bd19562dd8654948f2914523827114e5291613f827b04ea2912565c3b10e6528ae1828de4944f165c3e64a25945628942488493144d28965158a2509322b2a515c48f092a125c5154ea78b4212942004e7b85ca0b9c5968b3a980319a487945a3851e168a5d9c0531d7e0b325d5c14116752e260e98174967f134c5c48584967727f47628323063a3aca57fc1b7003a475a4fecc071d4e058c73949fb97662ef40ae8bb493f304dc09a89fb13f227f40a08b3f15fe0c7c1898b3a942b11142268a14848f116c12385f696df0ea424790d096cf123c22287930eca1eb25a7c15b02ba30da596cb291802309a594c15b02ba31ca33bce8926463a4232ac2a30ca90c86334829f0cee0c820f6c14103d91dce33484b90b7643ca2d1c2410b46))) (q (ReplayFast.packedGroup 6 0xc4c1cf85fb229a33f414b82b9110e207443a93f70e410ae6257817901ba1ffc8988844852f036c26385fb03660ae415f826b05b641f414b89670bea169451287270c5d3ece0048af70c1e03fa760c577098e45da67ec4d30a66279c425899919fa23b2390d12700ba1f0a38bc1ef04b721fc52d894a83df0a6c0f781d70e2e1c8412d496792ce25544408ac711ad2a3e497892111a62b1c43e45f3927226a44ab8923055719bc101c29b2831047615b8219286a131c00485f70406401c93280db017a04741db83b90ae615ec5c4826b05b6043c07f80710c1e064414b8099144a0aac4e68849135a265c44d89f11bc604dc20ac4b7151d0aae0188313073e19b42f9844b082a3b041558834882b22f445a88b310e6105445145f392ee378c2f94ec180420aac43d45f392de25ac44188d9082b12dc52e411d856e08641019265017a401c8e684c70bee50d4189839f0be604744a289e5108a089c2dc8415172e06a44d481cb118a25f42208305004213843a94415898e17dc4f2890f12fa44fc462814d09c23c5a08ec4c70bee086429c84d3082a2524424811d0aba244c1da8eb313061f2c46481cf02e91f2e0e3814d04461f2a08ec849172e06a40e588c91306047401884df00423172759c8eb1092134c4cb90f50a6633f602e851b224e1f0e67e840f19e1105626385f7082a137489f84a8882b131c2fb86e3043214e41cf84d322ae20b409b90630f861f1486b8eb30aba0ed417e8937126a1054118913f1155105622080530bbe17742c78401127a123c1768793082a3eca759c44103524b8c92881cb11aa22ac11893e10bbe163c0fb891b02823b042078eb2a2af16e47b945f38dc6499405e893f139a17cc45e913f819205da2f9c227139214e41cf84dd038a15b42f98907029a25dc41e87cb8042475a2f9c7c10ff21f2c80382b724a2238c41e85f312b62e9614d924a8be717ec30880ed139e224428c879a8407131c2fb82b7043250d429c8313073e01dc1c8927902ea09ac1368e5920a22e9449f89cd117a272441e82270be6137499a813704052e96371839f22ae2e944a489e51092088c0e28137227e48ac101d08d1476080c74e522b89be260a89fd323009a04dc0e2822302ba058c74f913f1f5b07fc9154ba5873e281c9ef893926a226a2503c231105a21142dc84dd038a2e9478b8a071f594f7e1cf93df126a4d444be53df83860c1435b53518b724cd626e93239e2e3b240ad8a3aa2af22ac46488b50b724c8a162c2c50912455a991c8af09520c147f752bd803628ea72cc3911cb149e61c892458012069404351fda39a0adc10c82d102ea47f44f4893ea44b081474f815d1f5947f60538c851fca04ea8b0cfa108223ea27f2c0a72622105c3658eb11fca0574455514d939220f44e7906311221f043fc8178a0fb15dc276505b8b1e09b426c84f102e6006c0fa905b14b6279c51d884a94b705e424c8a5aa0b7220443e887f1c16075c7d05001839606aa788c8af145622d275fc1f11d7d3bee0f88031157a2e2275fc4eb171139ee18280791799392e02e8dfd804227ea6f3c54300f235da6f1c441087e260a6eac49110e536a626983b5076e14ba4d5c9ab1b752f8e7258c850d9624d422c90dd08b636a46f18dd5063a03545f14da9927a103c1df8dd312860f6c30785a91bcd366e22d85d10626366c6e24da3863a22ba6cdcf4f1c9610447b44c859b52321478184111e21321620984171df51b2e103820d0d9530566d48dfd1b892ece6f782071b992eae02982cd03e22d1e22b85ed25e92c0e16685e328064bd2580c3d1254a131253ecc1514fa056c5814acb90de21b426e8e8a94fb30546cd81631b4529be5a78c0302c63a2a509ca13009928de50481aa942745646994a09839600c2501c04d13db081c6e245f3836e071448385f3139127a602681f9040a08342e88f2c93a305bc2c184f0938325a42da89649377387c2078e229363518439549ab881e104c6db499f882650ca4c3c5b50b7225324bfc9f30b7625224bcc23d25d125d604b887e92e30b8c70991fc92c713141e84947840a013249dc5bb1e59245e0eb8f2c922310f4243866f0f05243621e88b712ed24162d18ebe91f7168c5d948ef85da059a036c52d00da06423bfc0f5112d1cc621f830507461dfc398451d8a3614744f348c3918623f2472c8c512fa23a45d5892a919b41f4463ca7d0a8e150c4f548c3914a23cc46888272002245245fcd87190a0d6c6af48bb8802029245bc445087e26d244fceb7050a03d41aa92bf19a9225e1438262911f125424b889c90f7266446d940b110d211e42284db10911b8e337866d13c90aae86d81670dc6125c1d482ed11c2239441d41679676059c0b4815b1de9059e41c8c5680c318d4a1285a904820aac145816700c2074413582a9108d213651b8a03003e284a423c5090c6a187432c865b108e17b42be9334908f162c26385f690733ef47624829855203ec09747fd85420a8c53742b58a8601e451d8d2f02b63482030c6350b520184a1282ab0ffa17b431a8509056a14ba3fec4f100c11df61538218890b12dc9a840618c6a0184a1285a9048e09042fb85090a5e0aac264882300da027a030c6350a1214bca1282ab051616a42f1848500c11a460e388288c572f1461383871839121615581c92626073c31a85a90bc6) (q (ReplayFast.packedGroup 6 0x14c26982c100ee401c93281a9239a15741da8798858304740f882c313ca0b0416782d5286a14e424588eb031e0634287804b2499122e08e81f10586279416094350a721ed44cb848b0e8e418c4c18967200a12a23dac05d0a364932161d43505860d1c3da839107751ed6161834704b204742638053200e49948e6879985fa1004393c0cb19fe02f2161c2c305820474a1a82cf05aa14e4269848b0e4e236c4ca818f031a143c297804b15ee183c9268077159a401a393c7c90d6a1efc3b481f10a720e7c26983b50e8e157487480770e4e259c39188bc8e4f0b3c16a81c3011e02440258021031a2362245c7c10ff21f2435a87bf0ed20b04a1a8259023a07c4167853906260e7c02984d30bf605f40df848b076a1d1c2ae90e900ee023c048804b00b2006c0bb862d0a62183c1e887650e4e048c09088730042220a3b2c977004222f2393c21b02ee18bc391c8b505fe22ba316c05309a6191c8938e0b024248842f7c0ed0c45122e0be80530012134c4ca80730a66191c4cc851904fe1e6c3188887091648844c842c3858250d429c82c31392418c26d897685870b04a1a8259023a0b3c16a8539098e110416185ef0c5a063c0c6850f06da43fc4ca462d91d2418c26d88d88bdf0b3c29c839f00a606fc2f7906321fe2b1426d850f0c8e26122f7c1f1073e134c4ca83b50e8e15744d4897d21d20c1403b86b712ce2312161c2c1023a07c4371943504b20b3c16a8539058617bc1a382cf05aa014c31690ff0a2e143c0c7864711d918b616782d509a623a44ec89b7031d17be1a380530012134c0be805d00e614cc323835f8a3a32fa161c347026e0c4c1cf80530012134c22f84b109120f443c98765058605f402e80730a66449c32385ef0a3a0bac1af42c380a60b0c287818f0c8e15ae474851711d90b0e24484c7073e014c87f88e9031a012c1af82eb080226e4176897c858304740f886e3286a096416782d50a72131c1cf84d30bf620f44228849088215ac412818f031a143c1b6852f106a183c42084b109120b043e4917d0f6a159c161882709b643a45cb896f00ee0b12160c1f110921104371839f0f3245bc16088190472090c2798a07104115ae0f88849108a0b3c29c839f00a6134c0be81c10c5a212c323850f0a6615ac1da87bf0aba20dc418876921d201dc17f462d8a3209fc56287c10ff218b43cd85930b222074415809b1075096608e82cf286a0c4c0048259076e0ee4828857307be01cc17e8087200e47342ef867511c6263c4d089070e43017403c8cd9190519d633a88d911be234473f80791a6d19d617e84d3224e17bc4b68305131517be02e8cd90f85177e41e8825106e20c42b6c305224d09662c7811d03e2087c16782d5286a14e4189839f0e42183c31a83d1031e096441e88451092209422081c105ae13744108237048620b405e88190152305216bc6750bbd096608e82cf05aa1c8431a818f0c1e2bdc0f886e30b1e087ca1a85390bf60b5c26c84ef046e090c11e87270ada27244ad88e3127e0964493456d8882177c3f287e70f8a1b248318945281a21b216bc11d059e0b540c783d103e250d429c82b7062617ec39182d7046a08fc11e80bd0066499403b868e85af17ec29c82cf05aa063c391813703e21b8c10f85ef0e4e110416b856d128a2584474892b0b7209bc14d81bf15cd15b6391821f03e21c9c22086e3073e071c50b85b90bb61f943f487c50ada136c64088d3174a2472640c1c7026e320446b826f053641aa640c25912a5285e455896784861ffe01781768e4f1b8c4a489e512ca23ac12c892c85af0b5c4a2896111d224ac0eb85b902823a7a2f7c2cf05aa063c11b8239006617bc46288e9125621b40a0801d180517be10d80a7047208dc16782d5031e07c410f8539038e17bc16b892d12ca23ac13781410e4d0b5e22084dd05ae177a2f7c03303e20b541cf84d31192214c2f78267207a0ed403b939a8e4f08dc11c803303e2087c29c872710a617bc60147278e4e21bc221801d142d1c9e22084dd256a0b5e16b90628e4704dc0f886e3073e27344e4895b11c6071c1388727124e096449f8237047222f4019886909ba050400e8c0e84b309c40e381370536075c564872304b11c9e0f889cd043e08d411e893f117a0a6c26e908c8e4304740f881f30b551a3e05e862f119222ac42985b901523712317cc8514fa3f949128949266a251214bc0bd107a20b44108819015229f208ed435056e086408e8577052e4d648038b4924f2489c27845378ed20bfa15cc81d095e212a14bd435023a3b042c782b70aee136410c85390626134c2fd80db239a0a5c1da855d09e2072c13582db0a6e06a4136863901de01dc091914d190a416c365825a852f50d408e8ec1056e15dc00484d3052e0ae41358639052214bc0c542b9839e31a214bd1cd01b650d408e8ec10bf643d414b80ef01da14dca1a857709a614cc760858f056e08641cf81b324f2499405e809505724ecc04b81ef026e0afe15582bf00ba060215cc097057207be416882b105e09bc0f742b989a614cc189839f026e17cc15582bf00ba0ae465c832913890afe15f88e2855724dc4ca89550556248215fc8e911ce236c470866f09121a3a15cd12719720e0c643840f19010a5ea1a811d1d82163c15b8fb3001201d42bb84d30a66473406d84d90a72) (ReplayFast.packedGroup 6 0x1f143c582bf0422249215fc487121a0afc09b84bd0e1e20f215fc5f309661e4a108c83b12b224f409b924e83db07c415b829503aa09aa0c4c415023a174406e860f07a20a540f882b704d60aec32b86110312048c2d184c7014603640f6858f04210aee26380530b423a9c32393b306c20eea0f6c11d0ba207c415b80dd052a09ac32b84150c1e18440c480db021a048c0d984c701b2025c0f682118bf205bc27841ed8bf604742e880dd0b4618440f781370c1e10541cf8061032243741b982be831317440f882b7052a09ac03b81b30b4616cc189839f00a64d6419e8b49014e012c04b80c903da077482b81cf0312191c2c785e104fe17bc3488137011e1ab4349871d0ad619bc15d890f04222512348d0db106a20c4477883a8bdf436c4c7897711de26d22b5d0db106615ac3fb899111de25ea2b5c959249e249213fc821118a22f445788b31172230409b866f09622dba0f6c1b3001217442d18313098e0e7c03983b506da0d8c04390790396163c2f088e50cde07b441088bd1172230409b87f683db19bc0f681671676137c590831d02b63bf20f6c831126a23644a9891f026e07b206ec2b709a603740838b490316225c311418b80a61354085c09721d5041e26980ef0bdd037608e85d1082a195c00485fb020e09fc085818b0bf6047432b84150ba2041c085827f02aa002403a84f101ba2c2c2a1c155006213c4245851d148237f441a451d8a3a15aa245ccaf194a056c5df40dd82aa00c40048075103a21d44438e4b1105018e06e80631049042e13f815503e20c4c2638009076a13c42fc858f091601bc2ef87170a2e19ac24c817910021fe436d810b0923238c3e188de8917055427882b7001207740c880870922012c80380db095e0ae44f389af130a252c48a85430f9509fe0aa81f1056e0c4c263800909a6143c6d4853103ba13c404385f90922401c2c780db0f9a279c425898512961a4448a4107823a17440f88415056e131c26985fb020e09fc2988eb71672036c245427f8012041c30b811d0ba207c420a86570b660adc18984c70bf609fc1da862d010e401c93280db05b6029c0d9810900de073c245410986260e7c0c887170bbe04cc28b866b0932042447188df11b212dc3984109a24e01640848cb88a2f064439389ae8213016408486d90db61a4c400808f0f360e0c28c89a884ff0f44189839f0012335403a827f106a26544c78999110e26448e0866f0a320374258912719e21014516427f801201d41e883130a2e0eec1ce807706be21d444e81bf0a3a017413f8814916f21cc46588a301ba0a0445b4517908a212c40e8841104a145c0318cb9158e11a4678487b943a21ec269852f032223b443a8889224e147402e8a1691db134c297819101ba26dc47689af224e147450b49b789a614bc0c889b700ee06b480380db158e237c03c88d0943b134c297800900e2064441a89951316266444391c10a3203748938a1799720e0467c4107882a047432b8313001217ec08383b51b5201c40c8839d00ee281c41a89951332221c8e0851901ba32fa503c00900e2064443d8a0710ea287444e805d116d281e0c8835f81ba26dc1af88ec936f064406e8281116e23a428b8cbe916f06fc28e881490f70644422884b103a209428b93fa8fd321ec41a47e7a7a642a23f2c825003e2152083c313056e047432b84150c5a0024043900701b6002418982b7023a195c20a862d010e499405e80c9020d0c9621f83248f87236425b84aa8e2f21d470591268c5b134c0d581ad03ba072ca1585310ec9041e08e85d103e2105415b8313098e0e7c00484d30bf6021c803871704d606cc2458177039e13642f090310a624f4c2ef81370be61c9c52281070c5a21d2393c9cf11da15b44c241078932041c36c86db0d261f14400863122b601e45ab808f00b223a2245c1f109e221cc46585f90502122a38bc1f105a209b40b984f110e6232c2fc848b8b1e296a20ac11d0cae0adc00483b707720b0c043900701b6499439093f904d60b6c24585d11d7e043c07f860f0e2e22f441088b3116a22bc43988cb087e04dc44784148e2f00241db82b7023a195c1618087200e1c8493293f905b609ac24585d11df6043c07f860f077201c413680db05fa17ec393828b032215f438b448b80120edc15b86570586021c2e3932f09151c5e9fc8313098e17442fc858f03de1ed44a98717123d1c9e08e8657056e0b0c3908009076e021c9329007239a0ee417e84c700a6134c3e190c30a6a100431e872704d51f0e1dc800900e6055408e8657056e0b0c39083b7010e401c8e680db05fa0c4c263839f00a617ec2c385df09e604dc0f885e104d60b6c200810f01fe183c51287c1004222dc43d87c311c6237c476841510e91f0e1db8313073e449c1f18e0a8f83134c46c896d11062b1c4c2472180120edc04383b905fa134c18992f903a216040e985830bbe00c43b287b511b225b44b7872111f11ed60108b2102cd1e662708c368ecb22f445188b50ada22ba245c02f0772134c135817309e6161c31e853505160a4404e42c3839a06aa160c2b700120b5410981ab04b3021c932411d86260024a1a811d059e07c412c83b7077215dc828857307be259c04380730062401c2ef91cd0cea27344c78977117a238c3b284e100ba2ef212cc2b7286a096408e82d5098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62e1fe84df0da102be02b831309a6173405784b308ea062c2ad855907220acc1da81a924a247a427681cb239a3dcc254811d13ca3acc4e6418b80ae173405784b308ea3e042b688cd01ba13bc15981ab05aa0b440ee81ad098e134c01880d90246098c312818b0be63dcc254811d13e614fc4f245f3801201bc444883712de26b44d488df00b2136c67b456d8b9a12cc23a8f8106260dec1da856d0adf02140d6456d89da0bf423a85cd0ada3c5c77b8f03063626244be854111f115b623a85cd0ade15b4749456f89da11d42e68f728adb13b417e800909a60574254824302ea073c039853309ba449c1ae8f3e89bb23c4474854111a112f65d8814689670abc8f2447588ea25fc4e6416b965a05aa253c0bd09da17344648853095211d47508df482d7180476340af82d602ba23ac98713a616dc49f40dd85664002057c03300ae02bc06e8415823a48ac4f2411d89ba13844be40dd80ae00cc05783fd09de30da057c4ef0b9a233c4648821117a214c25488af0b6a007c63b405786260adc08e85b30cae105406e85c700ae4d64803922d014e05ac2778033015e0b0446488530952110e119922e85830ff411882bf0702307462e815d18110afe6318c0b183d08c66098b29184d05ae27687fe815f02bc03b839f09de00cc118816b119220844628633038e40f2118c085056905ae03b8313073e002404383b505fa38640b58831167601dc1cf8e1902d620c44238b4f184505ae11781c3012240f435889cd0d8a378c06240af90d221bc436844109da00bc40c8177038e214c25383fd04622d3c0b5405780ae047406e85c7082a195c15b8313020e02bc091821724b208dc11a823909de0b0415f885310aa2b2c0a08858858304344fb42bf847208dc01985c709de0a542d9805309a60b041da853305fa191c2c783ff07fa0afc3e8898287ff0ed4133c63304cd0afe1fe87b50fa2212215cc0230f31084643488610ada2152057c057020e0a5407780db082a047406e85c70dc6195c2d982b706260e7c2fd81ad24ca4cbc1ce80a727f209ac057806d039e0ad406f82b910d221bc40c886b10c6110410842b98dc604d415c89cd132e277422184b70f190ae6117844f245e030c26e86c7108a243c3498afe856b26b443289a9116a08c426e922e81bf23244108853116623042278210815f015c0868057020e0a5415b811d24ca4fe406e932f01da03bc8e680db0b8e105432b85b3098e014c26985fb015e14cc8fd836101bd02be189839d0dc6014c323858f05760ae4057803305fa12a43008b3302ba05a415a862b10c90aee2648372815f0ae426c8177003602bc15a886910de219443582bb10c50ad63e889cd135a0ad44cb42b9814e01ac15c89970f62218a15cc2b910d221bc432886b0577110465042b98f6227344d682b593ba110c65042ab92ca1ec442e4057823a03742e3841509da015a101c51d00c632fa084c0090569015e1018057021206440dec36105f9042602b820301ba105408e8657056e0c4c029800909a60bf41da83610582437410b80b5005e05dc3b281bd0212401c04381ab05a242bc155862307de11f2155c0530555042606e82b7023a195c1608217014e080c20a85b3001217ec06d8109056b183c30880fe85570ffc3234179803a40f2031c1ed00c621d20accd751aba0d4464140578406047406e8415056e17ec02b91cd07a24d64803922d0c1e185c9fc8077134e00bc0bb831309a6027485e853106e6281c41a88b30f6a25aa02bc0dd056e131c02980570802029411a8217016a4bd202bc11d01ba171c15b800900ae16ac3078611013a03fc91640578b1e080c20a811d01ba171c3718657056e0c4c1cf84d30bf608d410b80b5005e05dc02b81f504d6075404f81ad010a169c298862d0bbe1c5c28b83fd281612640bc87f90921015e06e82b7046a085c05a802f02ee163c101811d0b8e105432b8313001207740c8850f0c6a36a40438dd5200e036c02b87cd07fa05644d78b4f0c55080e08e80dd0b8e105432b82b7062600242fd804b00de01c40ee83b50e8e40d41609007265e036c01781771baa080c2c784af081a027c2d382b913ce27c44d789151196137415a4203a17a10320c4c593095d037e20092f481bb0374307861103120f4408e85d10b4610542fd82bb01be0a4c15540df88ea0afc1da8889106e26a44ab8939134a248c09981bf0cde037c101447591d2235443a88d7104a234c473866f038e0a6c09980df28310afe2698533001201bc07f86df03da32e46598cbb08d23ff215dc2b7001203743078611031203fc80383d1023a17442d184150cae0dec04381ab05a20aae15d80a483db07b402c847483db207402e88868313037430783d1023a17442d1861103e2105432b82b7062617ec14a826b036606240d69007073a036c78a82bf0cde07b415d84b31f3201b425e856b026e0aac65083291bce241c21e89028ad720b40eb882e897b249c4158921124a10f4108c137194107b6189811d0cae105406e85d10c1e06241ce9007052a0f4415d83bb21ba07b4287903106e507b62fd841501ba184408e85d10b4607c415b829504d606cc30783130cae06241ce900701b60f440d69265017a3c540f682bb057e0e7c10884d9227d12ce41b81370be50afe1ce89a9128a258449581d71f310846337856f0f7e) (ReplayFast.packedGroup 6 0xcc8e682110a1e0b3c16a84d30bf63c1c04d8fb3090a153c14b8531031a012c9268519139112162e884f300660c4c242851b10a622f445788b51d4228aa28dca7d189e3a741049401040a3c5c77b8e7d1e06452c5464485929224d449f887f1272252c3368484894f180410880570a36185c31a81f10b9a086c04f847509e600cc1898f070c22129c1fe84ad18ed184622385272062018c6498cf7194e3344681904d1961180611e81ed059207c411b85d10cca0844a3c896689d725244a189370cda328449c421184220b3c02b805309a613ac323810723a60b3431185f3a54a11f228cc0bd24ca01dc83285390ba213bc016868f052d13ae02b80530be20b32256c6011f7a12b21efc86d10aa1464438421184220de611a809c84cf002403788d310fa22a4495892f1056016428c848a842302f4164813100ee015c02982cd21760b3c16a818f03e200242fd806f005a17c404f86471e0e13cc1bc858d052e018c2a188b7116502be493891b0d96321202bc0530012015c05783b70772084413384eb059e07c428d83df0c8e01cc3878063217600bc18984f30eca0ff44fd44eb815e099c017858704220ee400483b700ae0c4c0b984eb0be6111c03981630e1e1d9470c8063176d17ce27580af0b0e134c02b80530da113ae133821109a6015c275861d0c360aa4974877f013913ae029864723161842133c0af0b0e08441dc82fd076e015c18984c700a600242f984eb04ce111c3238073058e0a542ef80630db615dc0d58087265e04bc2ea91cd0bea100433a847512ee263c4da82ed19b51b6e1dc800900e60edc1898b89152200c43b285cd096611d467b8bc102d2329a133c4eb0be602bc1dc83b700ae0c4c00484d30c3a186c13382a925d21dfc44f8ae117b201c403180b5152232dc2ea84750a2a334465381e91a0513ae2f980af0b0e134c02b805309d61b4630e861b05b61b42275c5f3015e161c10883b900ae0024223863909d601cc3874587839a1c82275c3b907be018c004807309a60edc2b1831304d60abc15985d50ac2021c6b985870db6055427584751f0232c467386ef190d1b6e27985a30b4202922f9c211015e0ee41db80570626014c00482d5059e07c411c8243031e173423a84f300e61d9428d86470e1e018c6538cb102ba33da28dc2cf0592134c30e861b01f6098a108c0af00120edc2c085730422146c16481ab010e032c098451b80ae02bc2be83b70ae6099c31a82111522173425984750772002422380730c7a160426984c7171209ac01882a90566036431280871f02049422f921f00c633bc89c8c868423015c05783b70ae6099c31e86350b02002410881f7059208d40d580bd09bb021c098426789a6187415484dc842302bc2b9858107720bf41db8057098e014c004863504220b240d5808700be473430b88ba842302bc1dc8009088e01cc31e858109a6015c13582a90c4a488404e41ed8c2e02720b1c21110c9042e59682311cf2058c76340af80ae02bc0f884c70012134c08584d90bee17e42ea82af042e02d40f685f30a36187430d877f113e01c4031802f0a8605dc13388528a37015c26380af03e2042c26c85f70baa0abc10b80b50a3517ce02b84c7015e07c408584d90bee17541578217016a062c1da84dd0a37168c94280a289bb0024269861d0c3603ec41491d3010e0b440d541ed89a618cc28d94748217015c05781f1098e134c0f684dd0216146c29885a30c6a17d42ea82af2246085a28dc4d30a5a187430d82a901f63ada26ec1ed076a015c057818b03e2002426e810b00de135428d81dd09e223347b7451b89a62ce40e7861d052609aa26ac2c7276d042e1da805700a6135400484d30c2e146c043812f00be0aa408586248a37015c30b80af031607c4263805309a60acc0d580dd05a213c48e986db0bf113760f683b500ae02bc0c581f10626131c0c885df09ba146c15980dd09e200c43b285f70bf2175438782170e2e02d402c83fd11e223a446f853f18e5146e1898057015e062c0f683b509ba06442ef80530012021c28d80590e2e185c09082c7025d146e46688f111c623a446f88d911a212e40e38e7f00f21dda26ec4dd01ba233466044dd832213c4018876519462ef40ad8cac83db015c057818b03e2131c2fd85f30baa17dc2fa86330dbe0644387806319820c4c0c8806303da449c1cf84dd197e146c4f589c9108a25f44ca89450ffa226433484b9026e10fc8da849721a5146e28d899b0a8223f226ec1ad0ade01dc65c8381106e26a44c5851b140907b62ea88f111c623a446a85bb1a02137429f856f11bd018e0f6806311b51c3e02984d30c2e048431c82870c391b7e004807300e20a440c781cf09e117ce05781f100ae131c029800909a60abc10b80b50be600bc50f84f10bf218cc0c880710522185c85786db8c4a1b464d3847c8c67134c75e462d8b46027230bc4d301de03b431245f38be60eea308c295013917ce02b80af03160c4c1ce80af03e20abc10b80b5005e134c299821900ae014c091856d27d213c40b982d1258515b601784d30a660024039817707fe0ff42b682be831707c418984c70012134c2ad855907220acc1da81a924a204c40398533039613c401885f70baa02d41ff83fd057e062c2b6cc0f177a1e3c638418b87fa0bf40c5883912f90ffe01883ff10a5)) (q (ReplayFast.packedGroup 6 0x116c31084f31b36273449f8977117a25cc27092251e2d07b606b90d10b9907560e0805700a60b3406b8617091a0adc13581ed08b6205c10b81310ba219942a781d50b13035431045698df6321209ac137026907b630b82b701ae1234135810701da03bc0e0805700a60b3418981ed0246085c017856908ba168c0514569856e115ca0186650a9e13b40bb81d4826b04d440c43758cde15a450287c51056493c41741ed81ae015c1cd926526ca1c2a0eac08503a9070602b8053059a035c0f681270382116c22b83750b1209ac92286650b73178c97a458980ae014c16681c108ae116c04f848d852a041a1bac05700a60b340e0845708b6185c04f42b58012072404341c183da049c06b8123042e473406d805700a60b3421d81c1056a0dd430b942b156e18dc2dc89cd1122274c4d088e30b12263a1bac1c103da049c06b8123042e174402b8053059a1994922826b0c7216a422c837507f300bc0b9437580ae07040f6812701ae048c10b85d10cca491413586390b520fe402982cd08b20c3c01984f323fa29f478888bc856b07040f6812701ae048c10b85d1056a1994922826b05260a2c2d542b583da049c06b800909a612342ac81dd010d07060f6812701ae048c10b85d1061e473426982b508ea070485e8375091a15640ee88cd1fe22e846fd448d89a6111c0e882db0c390dd62e88475127e249c4f485e4838307b409380d70246085c15a84750c2e015c02982cd087617ec1ba89cd127e22444e989a111c619b41138133054612ec13e86511016204486b906b0bba06cc0e084d9091a2cfc4e44375856a07b409380d70012134c1ba848d0e3a4d6c299471d83da0ad430b80d7024e0dd4246942b27a6015c02982cd28260272246c4d305b609ac31e861c86eb0ad430b81ed024e035c0918217239a036c02b8053059a16e424683748b730c3c2e88c8508ea10ec00480750b72018c36f45b9929224e44a6887f11aa24dc2c4c66d09760e8452e42b583da049c06b8123042e174418791cd01b6015c029800909a617ec33282b5020e4914135826d0b120a2c2dc853100de0dd403186d1190a1bec12d89488df71b2c36fcc93040a3342368c891139e238c563898e8b7316240f6812701ae048c10b85d10cca4914135828b04da0b6c15a8107061e473406d90510cea19b42dc893f1122273c4ad890711c6089c0998499053606d452b45b9a39a0c3c0f68123024e035c10b85d10cca49142c4826b051619d415a826d020e036c02b85fb190a1b448fe857104b616e436dc20522c1096e029887f1296235412d8ac70b2224dc49e8f0706dd1b462e8830f1356371233ac5d1139a252464286cb13d237122c4c1ed024e035c09182170ba2199415a810700ae014c16685890c031164052458983da049c06b8123042e17443328675056b014c2698109052a09ac32381a5133907b602b8053059a07b493280cd0569124e4f884af113511861fb8060856b015c06b81ed24ca0adc05e82190cae171c15a849308c2014c166800909a64f4c0fb90bd0b1249f414692f51e0e14d40378822895b067c0264493856a07b406b82b724ca02f410c8657061e015c02984d30bf6124c0fb90bd051a0a3c97a8f070a620dbc1ab887a892707b493280bd01ae0adc10c85c700ae118602982cd08ba014c37d42b583da035c15b9265017a08642e3805700a60b3480682b48573121c3c142b583da499405e80d7056e08642e386570b66029c18780db00ae014c166843b0bf61174206809d1e0e0dc40778107021e09ac32382b5088e4cb42bf802d095a232445a866d01bd0ad626984ed0a6600bc0e7868f05820ad20f6c05700a60b3430b81ed0b9a116c108c457013d07b6108861700ae014c16680d709a6159415c8131246a0a6416382b30c3a118404f81ed0b4e07da230c43b08b2366c4bb89b51122274c4d089070266124c1d184bb0a8e300215cc0cd0179084630b805700a60b3406b84d30b66084407d861d0aca014c166890508e908c62d9845b096611d2108c5b3001203fc9ea877d017a116c23a40d78422015c02980d7059908460f8805700a60b3422e8f0700ae014c16692a503e2015c02982cf0462474c16682c9169208dc27980330626084411a8611025a4fe4053843b09a611f431286650572118425393b9180a3fdc45744a796e23a74457446188c212161fe8f0888c307c427980330626087c9dc8bed181a121442988c9117a22bc25488c1026a030c336854f08c22e5425f88b4890b0afc41c8ae8857307c42798033125a216445482b9123d08c616782d5090a02f411a8231081a0632118c1f10422121405e82350c22015c02982cd08760b543008123059206a49fc84f300660c4c118858b094e2b0c2568853117a22bc45a88a51042007c73d44ad8c22036c4fc83fd095a19d418984d30bf6149c30782fd107225dc4c1896d12f625bc25b866d14f112b61898c5d27721452253c057072d08c616a82c9035207c4279803309a61a3c1fe8231072e1572118c39b0cca2334118448583e2180427980330626084416a805700a6129c166845d090a08d410d86570b161844783868f07fa12b461b468f89e600cc42988a9115e12a4410801f277119d6083809c8c2318d42d54485894e499416481f10ba2199429c86010492015c02982cd08ba0f4c21d807709e6) (q (ReplayFast.packedGroup 6 0xa3e42992951191031e04080c701450a1e1548286818f015c08384d31582186c31182b7050d020604e8009018e01bc0388053010214b42d3911081031e44025805700a6134c2fd808101b6146c55b82b7013e1144166836d076a0a3c97b926524a24f4c053855d0b1e50d41ee84930b664a52040c05709a6439430e8623200e0a3c040809e851f0d941da82b525ed031e02b805309a6125404e90e523da031c5608622818f015c0298495013a031c8f68451059a00bc29480d70b460a3c8c584f303ee143c164812f00da18bc2f7863706c20ff420a840105ea3172317c009076e15cc2fec2c3010d031e04e85a700ae031c0be85fd092a0274872802f0a52134c30e8623056e401c3178633158216a2319c05308a612bc16685511cb118be278862f0b8a4f6a300c177049109f62a8808684f307a494c40c784fa09e424a802f01ae015c02988d511b220943f28225089a0ec4063809d0a52228c0e191ed15b6114403182cd077218bc278921a818f00bc06388a30a520272063c50f104a23641d8844d044a1f9402b8053038647b456d80c708a2018c36382cd0f8a0ee457888e88bfb015c02984d30c6a0184861853108a2461a13ec4950c02027213cc495005e04d406b85fb10b6218440c885104fa21540c8850f0c02216411082790c6606342fe82cf0c7a21740b988710536214c335879b03864772319c1b3039e07240e8885318de4bc443646018322014c004828b031a0b2c9e981c903a204bc0308633010e0fdca04427d90c220641d88851005e04d402c809d0a52214c1fe822304f914a6029823d07be05cc9e985a523d9125624a851b013909f657e827c892b036c01780d70bf61804294849521760f7a221c205040e110a31cc205040e2a5a24ac02f026a232445588af10a62084439866d0466007c1d8827d114612540c8427d84fa06fc02c8093176a3eb45dc44958a1e111c29588cb11661254140879b00b648ea294c601005e134c0aa83fd09e627ec31c866709c2220c418805b00b225b429488d88ccf212444d805b00b2265c29488ea8ca3252427089348c7300bc0aa84f307fa30da300c02f01ae13b4317850f0c0218de01784ed02ee22ac4578853104212a4462801f2142308c62487c9040a1b2496a462f805e13b40bb81910c5e22bc42988a3104212a4439801f00b22ef2317c4ed0c4300bc300c3fd0be7105461b45ef89a614bc31985330c7a06349e9809c8bcb2b0431245d98376071c413451b8b4607c402b8ab70a3645022d3c5a7013d172e09a800900e6037c2ec85cb0916212440c8841106e113c65045cb91d621542e588248bb3265c43188350b9700743e8451b8b4a168c083809e895f1714332448b80ba33642454189932e221c0c4899881bf037c45a43dd90e212bc428425b89a604ac93292352385070615981aa81af015c90e80bb0436172c30b82af042e08e41bc406d871e0c4202bc05300ae035c166806d08b6115c0e0811d855e16e410c406d823a01b402b8053059a035c57685650382033406a935904b507060e0806d00a6134c05e935927024e1a0f6c4d326b24b4409641c180ae2c020b3d2a50599047602b8053059a4a9418980d700ae014c16681c10fe616cc053806d087607b415b900704621744916816707ba0fdc2ec811d0a36260a08ec44309b200bc0bb85e5023a12a22f2c00905860e5404345d980da07b415b80d700ae014c16681c10fe608c42e8922d050e134c2cac47d0c450a1e13182870506027228dc5190bb2027228cc053052a026c1358121125a06cc025898110910f7615b806d01ae015c02982cd03821fcc11885d1245a16cc053843b25ea163c2d4860f251a27744de8487139a12c41df83dc82cf01b406b805700a60b340e087f30462059c2e843dd88320f743bd878082cf0adc9168053059a117478383f702ce09fe01783de82cf2184437803309e6214c2708f7b02ce2cec28c885903ee4ba404d90bd27a609b414781ab0b1609fa28cd3b903d20c747f643df82e605dc0e984ec84ff21bc42b886110a2214c436885d07be04cc1d7829d0ccd08c615b845b0b8e2d220f6c0d700ae014c16681c10fe617542e680b503ab115c2dc41c180da4d6426993810c4a015c02985f3059902be49c88f50a8e2532036c057038201b4189839480db07b4083805700a60b3448281ed0c2e0adc06b82310246085c84b906500ee075408380ef239a015c0368635021a0642036c447056e0a4413581cf09de14e410b806d00a60b3485e82fd0062146422c848d015e146c45c88c90b2a09fa28dc0310bde18bc3484519806213bc051868f07a6146428d893e8463070402b8053059a0c4ca1341ed83da015c02982cd0462035c0ea83f7217a0272118c09f03db075402b8053059a035c22d8459046242f403085a9019a1c0c26a810903da085c12dc475091908c602b80530c020b320eac05700a60b3411880cd03aa08c4091805703820c4c1cd812500a60b3406b80bd043208445764231862608c40ea81c1239a036c02b8053059a035c00484d30bf6027404f845707ee07b40fb92e90aca0b1c136828f01fe1874332854f00de19d42988eeb04b61b4403185688463075406d805700a60b3406b80090bf6116c22c90dd03da159405287030c4213cc2468231021216a403781f7104647f45f186d0891b) (ReplayFast.packedGroup 6 0x8f413f4529844a08cc4a4451b809a30dc5f58651115514660b58c3689d7449c66c8cb90706262a245c00900e6229446888fd0916209a270cb21185d12a695d83c687bb12b474741599a3e12a41ee84af11b605641a9835b1ab112be0c28d3e8953361c6bb878f1981111e22387bd0b2224b224ac1f1229d124e5af82cc84a70f3c1f940c3889e030a0c4c51d22f206241298ea9277a07a41a88fce888f165c3de444391a209dc4794435876e1582143c3b5076e0a1a211cceb0846109410d44159246151c47943dd895a31fa0d5c1cb02e60b240d54375830a3dda1b2c8d1104e017447e4361859a0d7e22a802e867b0b34211839485eb05ac08342bba4e6284a15acdf91cd23f4c0018ffe8557081c1048dae851f014c88a428d88a60b3213ecf99142623fa133c451275509260bb8a1f03e213b20b5c4150951042647c891309c22292083c485186d037e4b3817481af108c16640c1899a0dc205ccb690065020614780a280db173c2698561062213b4466817702d6233c45588c9095216dc7b9405781ae015c029800909a617ec04080b708aa0b341cf80c101be041c03b806d086610dc2e78657056e4d6406d91e70132092413e8087076a02e4121817702ea025c9e1801b039e01c408487e90a66018c547851d0313329466781e919f502e604c80db00ae115400484d30bf600c406c809705aa0b3c0388109031a14d4461826700c61f0405c81890a860d7c410427d8382037416a825b80620362124c009076e17f2083c0c100ae020422a80b701ae096c93285cf0869037e060805700a6020422a82cd016e002427684f3076e15dc18880dd0866021c12d40c180ae014c0408455059a0e7c05b80d70012134c0f8926b00363bec01880df0182168c083812b025a4e0403b8a7300da0b1c16582b30c4a0ed41c8843702ea2b0426c85e1014a191c19e850f0096422c0908249108a15ac42788270bb215045bf83748493023450286af12fa26e44ca87630f5904864158a051255041e02b8081016e115406f80c10b4649ac01881f100a6134c30b80a50b424a140b782db0c4a11e421993ff0801030655b80c081bf0adc15a80c78b8a10da060c4d326b24e0430e408180ae014c2698081018e0a3404d80c103e2114c28d85a3059a439430e82b7095e401c93c826a818300bc063828f02ee1214040828d01ae002406082c905960adc0fb85cf00c21c3c26a8073236e17cc45584a927cd030601780c7051e05dc040828d01ae015c029800909a6037c30b90e5024204b4097861d0c4a012c0538077020e0b3421d8ced01821884223935300e503062428853115e208406083b115ae0232083d0dd005e05dc2428107049218844578a1504f9092600483b9088e01ca06fc02f018e0a3c0bb848501020a3402b805301be33b48f383cf059a0484096812f159e199472c83910aa20eec1b68b3481bf437401780c7051e05dc242805700a6037c1668249056a10c432b85f3076e0aac160896e856b014c1668ceb00da50d421781308557015c02982cd005e05dc24280d7076e0c4421888390cae308c16082c31e09092686e805700a60b34083817701ae22bc45c8a1504fa0ee41db88b3062222d4176843118a6314432b838118b5041e0bb8c05189222bc25491a91fed037e86e802f018e0a3c0bb84850492041c2d4860f01be30b2147d2091759037e083843b098e0204063828d005e04d406b80530bf605dc2f8826b186e0a3c2c286570a9e0c449228719025e0dbc06d84eb01be0132147c41504fb05dc42988ab119212a411986391845041e04080c700a6134c8c5810721ca1652124d0dd0102031c14681df005e035c02b840300a6143c03093d303ee08f490482490242488406d81070c4e09f431b83fd082a301463a8c0f18ae31ac1ed868884fb10ec263802f026a015c20180090bf6149c2c586570a9e154418884eb010e09f414782ab07fa2804426807910410aae188802f0e324f9c06f8c1b184230ac61492631839037e103815d162a037a147c4a7188631146238bb9189a312400b83db1d7109f6017827d051e129c5e4428f840e349c6968d29178a3474698831d0ff509f60178d9317ae35f46b08d6f1a460ff494c42498012012c086812d025e109c03b86650492153c13e4249805e18dc1fe841527ce422a063c0c7014507be2768966818f02041248617056e031c14a80d700ae014c71f81ef0c8e0a3c0f89140851f143c01782ab09da18dc1fe841527720a3c49642ab8b0215f4300826a851f00bc276863707fa301485993b91846110c48d41ef80ae020412480ef018e38fc228861701da036c01780d70bf6163c31a85a1021a06449e184c9057607bc14383b7062210cc21880a7024616cc32b81ad051e05dc26c939d0556284c15a87b105ea216a15ac94903ae24b2147c311032200bc27985cb051e1ed43368982850f00bc27683bb02ee0ffc20a856c8493015c26982870146092415b85e48493015c0638081052a0cf40518e3f08a20a1c02984d3025a04bc124864715820db43178a630c4a0eec2008391085a50d2124c057018e02040518e3f025e01b409680a708a20a1c01780d70012163c31a83f10b4210c42d985cf0cae09240bb80dd27fa021a124c0a3005e0924279828f07fa301415a885b10ba0bd60eb8858856b1f444c1844d0a31)))) (q (q (ReplayFast.packedGroup 6 0x24544818053025e01341cc805f11320e5a1ccc12f12061b24061805311da08144958397059a0e6420e8423125124ae02b8903025e23b406182050d924eb431f89430436014c1cb80d7062523b6364805704d2239c476895c925318fc4a1492390be254c00f882e825f2454481802f076e131c2699007025604bc2ad82c905960abc1ce817316da13c424285f70a31245648184d3200e47a409580b7062624541ce83b70ab5242e31f890a922b014c166839708aa0c4a486c8d91aed240e02b826909a6401c48285611206255c1f586c912ba3e0c7ac846d1c51241626981ad09cf0acc2734903a00e134c48185611129240e0618057009a241412a8f5f1a8e2cbc48149059c4234642568903870a23fa476c0571b7236542368dc691cf030c02b8d9504aa371a453c48107a1225606180571c5209547c147eb92ba18fe02b87eb0c7e38ba3f5d06f00ae1faa3aecaa712711d26096802f114d1c7e72682cc8deb13b42798553005e06aa194c8ff120e0c1447c42d988ae178c22d92f4818723b402b826901860ca436482d9275a3c7c1e7845100ae014c84d93bb199a197c50981ad1232242c30188f68653030c1bd805700a60b649d6840309023a041e78451059a0ed417e83291c6a3e349df8b868653030c02b82d9275a100c1bd88ed061a1d243ad8ad91c350b66061837b11da1c7c02b826909063c84740890312ba386c9df8a9f1e461d7482f83c5275e0f4c86e8870818723b438f80c305b23c8470d8fe31e450b66476805704d21b2416c8f210652257423683111c650ca602b831111850b6636483cf07a60f4420180c31d02006416c8eb91e490b6636480c31d020f4420183cf07a61bd419489a51e420e0447680571c363ca43579287068e239c1f882d886530b74476871f099e27bc3a6832906191bd636483cf07a63a0406188ed0e3e015c13489570dea257238fc5031e411bd64f7832986523c82364c05700a61202107c957136617fc4d741bd85ba4842061cf1d1e4223b402b826922f2120c481895d134a030c4e2830f241e230a061c8ed1206132437a892921ba0fd4476890300ae09a44ae80531e0e0c4433f8431018627842ff89df037a1902061c5b3014e015c55f85c512862774110829b041e1c7c36480b7018621aa37ac9a500ae09a44ae805316ea277c2ff89e121ba0fd4783809901360e7c188867f10d622544618431014e12641bf85c50dea2772481c46708da38da477c4d30ac209f2476c0571e5d23ae80187c891d30f4c2d3410183be0402473cf272822389a46fc5cd2706175246dc6270a5d236669c819f1da9235e02b942885c7063c967819085bb0b8c8bc82dc91970ed41ca476b8ea21daa325c64b2395230e78f938f1c3d22ee0e988b7a2ce0c42453c2c902e5227e96390da913b015c26b489b80ae4ea2170c47323010b7617082dd1e650b8e17082e31ea5226621282cc912f13f44fa47c98ec21f22444d2650ad91f2e00887ca90a34bbc4fe885102d23bd2443c3d303c5220e69d91291c4521ee0c28cba90eb3dac3148f6690e719840d4856090e33d04431d0c51c39218616e936105ed215642a8015001e301a42acc9d00222eea428c15b13f921360ad92b2908f185c17b44af98fe12bc68f4637a7de4cf4a28444b85fa18da16bc4db08960b5a422c233018920ce2fa91c508a602f2411c40f14350ad615a8fae902b32346488c8e900b140c3d448018ffa1bca3ffc0410a064eba3fec2e1007e40fa3fdc7430e9e0c6c184830b24ba463430084b70742495c247843d26f11fe601f83830e151fde01a90ac8c6313f40f5834f21f516761c18ae28693067c9c9909f15510af602b909884f71fdc1a490190e66435c3fc827b057a1772071c13301c50af615e822d0c62167a13dc59d0b3209ec31847f78cd619b42cc47f3803217923e8c3bf067d1f2e5d1911a8f931d0c5a047c5816e04b23b9c43f0ee51f0e45388a500191f0617390ee8f6b16bc29a83d324e11ec61ad8185268e43e216fc2cb025901ee16f907f01662bcc35d807b0d091eb69eb8e008f3749649cc478d840e1e323ccc4fd28951e3e3c78f3a8f231ee42a4478f85c614048d5478da48645222bcc2070af11e2e17084fd0f51160610285808f0700446174781868e4592254c46709511dfe8af8d348efb0d3c8c883d30a3d1dee2f0938d27d11dde0f4871c8ecb015c1738a328e6316ac2d7845723dd15e6008934489df15e42774727837e017440a4721992a32cc12a8cc68e3b05a438cc01102911ace24f925288931124359470f87b64e2215cc43d05711c2e16f92408e0701049ab46fb9c0e0182360c2250d811b4609b8b6484eb09d440246c385c24492068c2df01a10aee15d8d1e84fb0e7413e43ff876e0ffa105c50104151ade16f92b68d5f01049d2469180263eea347c385164d19d62818ab08a0f0ec435b42d98a0e0b62304c2df0c11199e1709452888f0f4c22342818502296a09ec0410279199627e92aa8c8f0b7c993463d87a6243231bc4571d4d18ce157932e8c5f0abc9164621839a4a0230bc0190d85183e15191b48c03006417c45fd8ede2d82013c02716a917ce00c920a8bdf0b8485845e585be47fa2e5c2e12071169e17090b48b2b06440e791828b231044586458585c649fa2c0c2091ded15b62ea93550b9d151e0c2911a8a87) (q (ReplayFast.packedGroup 6 0x61488e42c582f2097c11888950a7a0b64029805708fe05e418993f310e2232c16243a582f2030c02b87ac85b3100c16e81790846133c830863f078d0b160bc84230c7e25ec4c882ed0f49097e16e837b046205e402f805700a60b6446186c9275a0f3c2018451061a0b3480d839104be2254162853d0f410b1616e830d0e9a08c429d891884630b740bc8057058a08c416c88c306f604a4487805f00a61b249d683cf0806114418682cd20360e4412f889513d615143d042d980be015c02993bb083a4eb2118c12900ae014c11842c5825205e4269855d1352225436088c6846311fc31f89d88253002402f8129010d079e20a893082530dec0bc82c511ce014c02f8227059a079c02680c300ae04a492382d90726230c1d7840308aa13342138421061a00bc43884230e8a0e941189075208a075c426864e875f05e402b88c306f617349d68423019a02f4075802d090a0e960bc80c300ae3e445fa8bff15c62ff216cc05f02f20b14473822703ce0b6402982cd019a015c9c580bd0aca03ac16a84f323e50b660bc805f058a239c0298227059a10941ca42c580a6017c11382cd03ce05e402b80a705be0b641bd82c511860e4c7d2831309e611543a442d9809a030c10280a702f207b49ac812d112a0abc05742c580a605e402b82c5080610444538422858b0134061820515e504be102812e8463030c0bc842300ae0134097907502aa3aec32784f300663e44a2f8bf883cf05e475f81f100be089c02b8053059a115c229845b03ce43741e68313006621c4211847f118608c420888e7023b047405e423182f2015c18988c3018627144e989770c060c747c88bfe844f00241db8086843f3e445f741e788a6015c118926682f3017c02b805307d605e410f81e70cba089c72c82cd26b2109c1188b12844f030c02b8269043e24cc1f5805f034a05e40f3865d044e2c4c0f8826b04da0b142a889610cde0b64417813700ee14e41d288ad04461a2c0ff804c874b05d40b984d925790b1602b826900be0fac0f382270aae255c4ad853900ee1db417f8952844f015c134821f126605e40f385c512ca089c1f5855712ae15444b083a5033219742d9805f00ee030c029800926b2097c16c87c5014e11fc417813510be40f44ae804d089e193c0ff863914d1079e02b8269043e24cc0bc85b307d614e402f800909a625a42ea85cf0cd2079c15181f111ee06940d3826b04da1f14042882f10be255c2ac90951d7e22b409a82251022070c835421f80ae09a410f8965243a0b140bc83eb00ae09a42eb85cd075e4f342a788f7037625821d7c5b900ae09a44ab817907d6256c22085b30a72017c03b80a7075d0b661f5805704d215444b081c7105d0b160bc805704d200241628969157e171c4ad89650c5e217c9ac80a7088205e41f585b30a72017c03b805704d20b644ab83af92a612dc18282ff0f0a106a16cc1790b660fac29c805704d2153c4b083af12a50b160bc8649043e48742e6421f82f2172402b8053114e017c1f5906500ae09a44ad805308fe25744ff821f059a0e444ab830512a5087e0f882d902f1079e32481790b660fac29c805f00ae09a402984d303320a9472c85610d920b344ae84b52126202c86b856f00ae09a41f5805f0d92257402982cd072605e42d9800912ca173422a84cd083e254c42f86bf13fe0c6c91e417987d6017c061805704d2014c933896902f223dc72c82a5059a10ec364882f12ba04dc0dc81e7126648742b2895b275a087c0f882350c9e25944e086391239079e02b826924ce25a41f584d302f2017c364895d096a23dc41781b9026e014c72c82cd08760a942ad86690a72030c026820703f6053484988ad1016204475f81d321ae41ac4b285dd0bb613640f38175047a24720bcc2b302f2029c096417980ae09a402f808512ae20bc1d3807700120b14259856501d6217c0f888ad12ca070c0bc42c580ae09a402f808512ae499c4b483eb0a7201dc0298009126629cc16282cd12a616f44ad8655101a0bfa2dec05704d2499c4b482a3001202dc2de885e858b015c134926712d20a8c02f808512ae20bc1d3813709760fac26985590cd214e403b83b912a62554364895d09120b143b9844d12b602dc42e46c180ae0adc33146398cda07a40f28ae687d7015c13483eb0d924eb43f545b984364d6415785cd03e2085a2b7c1f105b10fae02b82690ade255c1f588f7258a25a402f8077001229cc417812901ba02dc1618033115a217c4b0801d0a7e28ec26c810a8adf015c13483eb09b715bc47b43eba43a015c13480530b72217422a84db0f8a0b3415b83ea89b7015c13485b910ba24cc0618205016e136a2dcc05704d224cc150805f0186014c2dc81290cc625a42de82cd07d61204103895d027610b431f45bd814e030c02b826900a610ec212842708421144229847f21ba25944a9895d0b6e16f436086391c8e3f642358fc08d8339547fa846b1fcd18e6112831d063618e22dec6c11dee0c7478145b980ae09a449980c3128e136a1f5c05704d225a40cc8053090225742de83eb0a82255c1db896089b7100c06180571b8236546e38a0309b610a46db91b91b71136e02b8dc71b2a09a40298dbb08d611fc4ae44238186015ca0d8e22875f0ebc26d86ec83ab07c40ea4399a80617440f885b8825f41740a8405fa3d2) (ReplayFast.packedGroup 6 0x214062c0330172015c24280c5035a4f343cd85530baa13c40e18267186d031606283b702522eac27941d5968e0b32094c129018a0edc019848501720c4c0298c3702f2070c4558651126a0b3422b90dd107104a606283b701720c4c029821b059a0e6c2a781d50b99031605c84f1025207c406284c70bee1ae40bcd2650ba90316019848509e230dc09480b90626015c02984d3059a0e6c2ad8b930732070c13340b9818a014c05c82cd08aa00cc22984f308a2100c2428c37185a01346018bdd040a4cdc0f186f08253121401984f30a3102e606280b92762002426383b7076a13c40188129090a089c0388179032236a414981210319089e02f810d044d08ce1a78c70844f03149d880b9098e0edc0948485006213c40bc812113ed05e616e83b5076e0dec02b84d307fe14cc42882bf13f64e8430b8351007649a41a041298062042606c82c90261031605c93b100a60314084845504860b341db812902f213b4101c12102e905e612180d900360ed41db805f02f20254087810d1036090c02b84d30a662a142d78a9109b205bc1358299031232fc7618937124247044ca8835044209dc2d8418989a614cc28e8aba82f30ed41db839f06ae02942d190c11b52080c3f4412980a6017c02b8009012e0c549ea41098172014c08482cd076e00bc0bb84ed03e205cc090c2cb0261042622984510a86028a06bc8f90212215a062c053043649642e4823702e605d427683b706c102e605c821b24b217240bc80c5046e0fe2062c0b90436172492c817900be014c06182cd16be08d40938216818713cc01983b705e902e606b8031018a030c0cc80530172089c75f85cf0a9e0cf205cc0d700a60d8406b801b018a02e403b93b100be015c02984d3073e131c1c883b5071e19fc09386630b9e04842fc817515060b440e780ef20aa14cc03186450fd2147465f41218b9e0ed41cf801b00be002426984d902de178413592cf021e04a459c8979051214cc03187e9031214740904129876a017c02b800901fe0f2435980a51b520b4c3ef80630a3a333c40a8caf040a422a06bc0c50172030c03b93b100be015c029800909a604a411984530b8a0b349dd843307220edc1da812701ae05dc0b98a1f0bc20b44299807303ee190c13287df031220ac523892f0a3a247449888d30bfe1c9a06bc4f1090a30dc133804d09e230dc0cc814d01ae22bc536831b18b5099e49a88ab09be2512119c0c50172030c0cc85cf07be13cc119851904bf015c113854f0b160b2c923423381720f7c0948484844713cc28d40c58172014c11182cd08a603141ef8455018601dc24282330606070c45581b704bd070e5f581c31831097e49a89491156141c416423388a2017c21c83cf01de099a10fc54f0cbd0316029822306c102e6061819900a60b240f880c5043e088c166845508a202e210fc05700a6173c3318e5906c1031609481f105aa017c02980c509e6087c11182cd08a2099c24280ef079e10e41c98fa50a31088e263838f086d087e0f884f302520b2402b85cf248e0bd20e1cbeb1b5a2f6a062c12903e2030c0cc805302ee08f427682270925030e02680c308060dec9bf81550062100c1bd80c326fe2ad410f88f90252215c011844d044601dc41383b10386024435886c5018a0814616421f8186100c1bd805700a64f340268ab526fe07e40aa803102520ff45f585cf08a60b341db84f1180a081453e41ed82ee072c37a81cd83e205ca094ca8b0251030e061804c837710749dd412980ae014c22a926b01b20b349dd843705920e449d140df80ae037a084c01f104d037e16482cf04c9030e06180df043649642e48179037604241db828709da09242428128821306ec92c821b0b9205e402b8abf00a60b3421d810905b20ab437a84850c4204a2084c21b0b66017c47c891310ae209c11981270762007c10b8753046e04220ddd25904361724017817980a611545458239059a0edc51c803081bf030c02980df08aa0b341db83b505fa05e404288f482f30b7402b94211b6e0814544926b01b2035c2768243094d037e0618db700a6037c1668391076e0ed417e8179040a3c7a0bcc02f11ea24d442d882d0356007c45584f11072317206fc0c308a6114406f88f5126a216c37a802f105a2c6c0bb801f025305ac62e40df805e035c2428081810205da06bcc45040a2f82061c05327760e3c06b84550436021401788f910ae23d4413801f17d5017e02f8129010a01340f681bb074a057406f817900ae0c4445788c3063e00c40bc80c300ae087a06fc12900be07340d280df03db04a402f81cd034e069402b805304be0b141668bd90cc241f40f885c70b8a05cc0f680c916910b1612f81550252017c0e681a7058a15c416e805702520664026814f20224e843d042d98b9a173c2138736858b015c269855909da179c330425f84be07c4279425f839a014c12f8c690599097e094805f034e13cc22985e708b608645a441cd8252097c0e681c084bf1b040bc889502520374118804d074a057427881ba84632314467853f116906ee0bc80c300ae389412a8f74825305e426981290376157444a86c1119906ee02b805304be06ec23f890a837705e412f837b0462017c03b805700a60a740dd82c50a720e4c461847f074a068431f87090e0a1ad43df88410766418c87f8091146a))) (q (ReplayFast.packedGroup 6 0x13cc01788af1192214c41088a5119e290c7628845076206e415286c716221a4c049804b0306187c45140cd82f204a421d84c7003e029c02f8313019a00bc09180bd0736153c2e680eb0aca121411a81b389e630dc6168c030366057402641b3917a232442988a9119e07a42da928c819b04a4066801e82f304a400f80cd02f104a600f805f00ae014c09282cd076e0ed417e8179016e02d41898b130ba211d40d98243003e014c02f82cd076e05e41da82fd016e0c4c05a85d1024a015c5898475025206ce276816b00623b2478b8fcb1fde31dc0ad8da282f313b409ac02f02ee0bd2094c01f235a0f7a082c2cb05a2099207dc6e3026a017c04f92f501de163c082928d10d221b4435886701f62062082c6e3139a26f44f289dd109203ee1d982b881eb111c3de859313790316537804c81731b6c642409985ba2b4202dc9c50c92175449f805700b6256c3018fb11e3608146ff405b81da017a00fc05f0172007c062812902f2016c04c86d7020a0bf407a897713a6238c07d883d131e017433483ad026e271466c84b509122d9c4da90ab012e006c1f1889081eb1b5c2ea831301ea25344cd884f11e201740d983d10ad106ce07d805e81eb1b5c2ea831300be06fc2dd81b301ea018c36f8cb083670f440d941bf897219a417e805f01b624d4416893711aa10fc1d4813700ba29740e18cd916cd06ce64285bb0db6371204cc05303660ed4166801f013204a20d9c1b300bd016e02f810500b606ce0868356820b007c0948053076a0b3404cc45b0b11016e06280b902f2175400f831305fa06cc02d83d3079a02640df8105106220b417685bb1e7d06fe642894d13121b2c1768f97040a377a082c63d0baa0c4c1e983cd190a041449a85bb127608146e24105897219a48168751075a1754176810508ea3cfa082d26b048e006c26c83268133031405c817907a60f3431e805700a6134c4b68937106a25544cd83b10b7604dc3f1847b1321016e0d980c5017205e42ea801f00b624dc4aa898d133616ec04c89171241016e0d9801f018a017c06d805b1062213c417883b087e0ea433484b90132025c415881d04de04cc24b923280b705e400f80c500be036c0298137020a25344e1896908b2026404b829b059a24c445083b703ae0884137805b092e27ac58e81be820b06cc06280b902f2175400f8057020a125c0e181e31102223c446893b15a6075c43e41e3812a025c4ac892503ae24ea0e1c975127904160d984b90cd205e400f805f01b6070c49a893d0956025c847810510fd070e0d984b9075a04dc06280b902f2175400f812900a616ec1518d9b059a0edc0e1895312c210fc3b983ab0a72136a0e1c93b03ae070c04a80971249070e12180d900360eb40e18099218223841f1888c838712e433483ad123e21f421f82730fd906ce06280b902f2175400f812900be036c029883d127e274c4c7895b026e19a415181b3136a116404c82cd124e025c1db822104de22444e48497037f071c52b41b3907a25dc1d8898f05fa017c06d80090c7a123c17681b311c6073c2ca90c1031a27dc149850f124e224451389ce836719a409b805700ba06fc1388cdb1956337432681fc82f3007c09482430d7104a6062801f0172059c094823904b504a60bc8129003d05e606280b90baa007c0b3805309e611d416683b702d63dca0b3c45b0b9a086c23a80d50919031600f80b9018a0adc02b812916fa2c4a094c03124d5031600f80b900ae014c12180c52206116c0948217162504a602b82cb056205d42e8821f09d9031615b8057279a04a2061c063031232fa00fc01f018602e402b802f02ee07b40b983df0596496406285d503c604a63318e590261031600f80c3005e05cc165805705a2099492c81d3036605dc26c83df143e07b406280b90626017c02984d30cc204a40b393d30b464fcc818858f0bda14c416683b503121f7c0bc81c318f62f9c62f8417127d05e618980d702f232fc79c835903de26244bb8985126a0a842dd827483df1f9418e912682f300244914129805e002409481c31246075c0268f231e5a4c446d94129826a23d449a885b126625344168945076208ac14e826f0a82423200fc0c30172015c16481f1046e037c11e85d10cc211d40948621005e259c26c8167187e035c0bc893510b6007c4164179826a05e4434881910de21740dc81ee82f317440bc801f037225dc4c1895303df09bc87e4179907a15ac0548dce82cf00bc48d891f10b220ac00f81c2825307c40f780c2818b030c062812902ce0edc0f741678172014c0b34129818a09fc06140c5818a030c05c805700a6002426981f11d7e089c1da802f02e6287c168853300e619140c48c38818b02e41e680c300ae006c0f680c503e2089c0b982cb24b204a42ea86631cb205e2094c45703e20fc42fa40c58186006c0bb80b900a613b41db8166818702e406183d10252031402f812701de0de410b40c38252086c062803301720c4c1bd805f00a612140428127042e07c427980c30b9a0b3412f845d02d60f4c62e8be522ea31aa011c8bd10d2008c4bb422780a61c7a0f1c0530baa179c8814129825213cc27883b7175504a60628077006602e402f805700a60a5c094812703c617442ea81f10cc6396458141e3890a00cc0e188ab11ea24d442d81b7045e11341d88a608253) (q (ReplayFast.packedGroup 6 0x4b9c09281a900ae499c061804d019a03ac7c080f522b20f741038c3b02b622aa07ac919040223d2075c01f061e02bc256891911fe241c19483850b763f82066c01f061e033405788ef040e3512066cbd51b1e34846a8815b040e22aa05dc01f0eba0ca410391588173064425686ef224e2342049c9d10047024c011805328c5026e10382051bd9024e05d80230136024c93585cd0ba20ac45be409b8046014c93a80bb0046015c049821b24d6026c06c848d24ce11d204dc09b0046024c93585a9043602ec164823f017203ac23a8f848187007c02f805709a6049443940c1803e015c26992670ab102ee14780228173015c33040a980b60702049c02300a6205a02dc0570209008e09a802f00b607c4029802303aa05da011c053059a017c004809301fe134c00f805b03e2026c02b805308a6115c18883d121ba02e497a9303021e178c2f6837124ce086c1aa8535167e058c3ef8189037e008c2538b77190a02a44f640b988a6115c0f8811c8127014c02d8057059a115c049847a813f140c23383ca8127014c14683cc80db437c016405b80be027c077805700a6016c93382b7059a01b40988427017a02e401780928173007c02f805700b6499c15b806d02622acc02982cd084e026c04f8a5f27f24bd40878f0704d6198c277803301e901b602b805b00be0adc3318053059a499c269801f013e0434087809b248a09ac0c6806d0ba2500c05180c1241208f429a8033090a16340b5818918e101b602f809f021a043c00f805700b60adc3319245031a09ac03b853900a6134c04d8abf046e08d418780a31e0e0dc401984f3090a14d42c685df02d628ec472405b80a6030c036805b0b9a173c05d82cd046a2d7a036c05f0186014c0538123059a10ec03680bb019a2cf411a816680db007c26989050ac2014c166809b017a114426685a9014600bc97a920927a6162c036405b826a027c04d801f00a6086c166813b061e4a9423a805b0436015c6e280b9129624cc4a685ff1f1104ee00f845104a5030e02f82c9055e04942e7802f07be030a09ac05f01da027e02982cd013e017c04e805700a600241fb83e5026a037c07d413580be015c029800925d203ee23d80fe81eb1214270409b80ae014c47d809b01ea0b3433080fb026a0274569809e826b11542e88239016a085a07dc053059a23ec02b82950c8603ec22c80950b5903ee02982cd00ae0a5432183f711f6014c04d80f5059a015c33082950c862a1421d86630b5a03ec35181350be209aa09ac057013603d433188fb0aea04d207dc5b30ba208d410b826b014e15d407d40f591f605942e7818b0366437400f8053059a017c22a81c302462414053813b003e134c2b080f514261dfc0f182070099078e00f805700a624e442d8949129a24f449a80af074614a433684bb08920bb443f8937052a2a1429685270c8623544a2858f036a0b5a0e1c01f0b9e017c1f9902b079d062e47d81650315016e02d89d28367059447d8e3f031711d42e7813a82cb026c47d8053017608dc11c823502ca38fc2e6821b014e0b3421d8167806612140d940bb8432085c05d85cc82cb015c02982cf046a16b43214129803e02bc6a040f59232244c2db88f4813703d404d802e81eb0adc02f82af11f6049404d82cb059205cc2e780c3890a088a04dc05300be0adc09282cd08aa059a040c381231d007e07a809b010218b404d80f50102014c061801f1b5204a200fc0f5010207c400f805f00a6134c0c884d502ca0b342298313024602f41cd92510aca171c2f3935d0ab5059604d8009076a01c2061c1651b52030a0b2c09b01ea0204029812984220b32061c09b00be0edc1da90f50185026e07a808103e2007c02f805700a6134c0c593b108a60b341db83b5005e059404d810d277649241c68ad50cbe06b42788173143e0b2c2998265150a06243ef81bf0252035a0dfcbbf18b20d44632416581ea014c0c5808108a60b3401783b5076e07c402f84d305a2044c148829502e614cc0c484f1037d026e029818b0102114c16683b5076e4ec400f805f00ae04340e1809b02ca2a140c88189037e078c24a842d0801078e1f891070861070e02f810d01ea014c0c5808108a60b341da83b703e24bd405185a306aa36a40c481bf246e10c407783ce837f03d40178177090a0ffc6128c1102ba31c20c5c08103e203d400f805f017a15942e3812306260e5c1ce83b7031503d600f80b7003e032407a405d9056234c02e892081eb0c4c040845b00a606fc07a85a3012a0b341db83b51b520d5c0c880c2837f020422d8053012e0b341e9808106f6015c0298009076e0ed49f9807102ca064403181bf0312168432041bf977e329466b8ce300224c5a0b2c3b5076e020402b84d31b5216840b240f58102116c02982cd00a6020402f80a5021e015c07a85af0c8a07c400f80a709a60e7c1db83b50a66287c27882470b6605e606280ef118222e441088c5117a04dc4884129809a34fc0cf8f7681eb0204548805300be029408780570c86293c1e690dd08b6002416683b7076a36a4278859503124e8461c8f631d1a3d5c79c8f7907b6004491440eb888e03d449240cd967a17340754093846e0f7a040c129019a1154228802f0102007c09480cd084e015c0bc821f08aa00bc2128451276210ec05384f31636028c97980c5090a) (ReplayFast.packedGroup 6 0x209c09b85d900460e7c84682210c6623d2048c01d026101e6010801d003e00240178031048605d416581cb09b9018e048804b009a134c03c88fd2426018a057c94f0359018e025819100be015c0318a85133203b407787c712a90246011801f068e0eea047c1ad129e06a203cc04b00ae143c0c88189150a018a010c02300f20ee417e8091011e1a540118079077200842bb8177018a22ca047c02300f200241dc80210af615cc04780730aee05dc26980af106a22cc6fe896c815f0244011807900120ee4010857b0ae6023c03982fd19b10246011807900120ee4010857b0ae6023c039801f0aee05dc17e8311012101e6010801f09a6157403c8177039602ba048c0c5115e22cc45181bf1d86449c18e8cd680f3008c00e84c701220364935807901be08fc11c80c50dc6017c06d88c5104222ac45688a9026e071c14d826f03ae095c5644091803e134c010855d003a4b3404884f101890246011802100ee007c26985590a720074263839f118a20840e38485147602443568769062205ac39180c71179008601080b709e2008403c81ab003a007c00480bd09b902de0108079012e0134011801f00be015c0048563077215f42c180a905fa4e8447f808701ae30ec315808f091643d44688155017212ba047c00905c500860268023003e00240bb808f07720c4417e80a911fe209c45288f9010e008441c80b68153017c0d681270585023e0bb804d003a008c263801f00be015c004808f02161f0c41088b5118a06b405492c5024e22b446781c103ba0a7c16a925911460364455827110a6089436884850556312a047c177009a007c02b8009018a1f0c962823080b7007400f800904b22332026c01f0012066404381990046007c02d9077009a023c61d8079003a121405e8130815f07342764097803e0c42047c01f0332007404792651199023e256804d003e0664011805b20ee0ee417e809680f3007401184c701b249ac12184f2809b007c0cc802300b641dc02f800900f20ee4018857d005e0bf40aa8595017e43d402684ad02b101e602d802309e20554276801f0622066483b801d098e015c01780bf009a23342568d370cbe198c06385e1058e1be415d8514809b007c0cc802300b641dc00e8dc1009a007c0cc802300b641dc50982052102054202ec031005e090c5c4405b80b6007401780310486080a02dc05b02ee007401184c70212121202dc1990046007c26980af187615741dc801f06220bf4270401d8046007c02f808f00b60ee418882fd005e048c00e857702ee121405d805d018203344578821116a01e45e6831b17950336060802300b6023c017801f00be048c1dc801d0aee05dc24280bb00ba30cc2b982fd0622214441c896f106225ac03c92fe8183008c02d808f005e00742bb8177020d02ee00e801f00be016c091855112090176011805b011e00bc00e857702ee12142b9801f07720bf41888857114a23f447c9305057e20e4119401d8012007c011805b0772017c091808f005e0bf418881ad003a017424280af11fe2294160857d0b060b8c24540af895a2f1a02ec01d003e017c02d8123062206b413e86c1011e00bc0e98173046e08f406f80af03ce075c7d18956803b007c02f802300b6048c1dc8311035a09f4360808f005e0bf402b8053017643d400e8ebf03a605dc0b98237047a15f416780df198219143ef805d0b5622fc2b5808917d1007600f805f024606b4047802f062212145ea8c6118ce00741c188368177007c02f802300b6048c0d680090772023c017831103a2350405d82cf259e05cc0c8801d0afa042c41040bb80be008c02d801f024606b4047802f0622350409281d1031e09ac2be896702160074410405b81761b04047801f00be048c0d688cd00b60334060401d803e007447f88a50e5e31841c18c66803b007c03c8865116a007461d40cd805e092427840c1835a007c004802f02ee042c2428821116a1f0c03c8bd480b7007c05d805f024606b436088cd011e016c0178c3a817b0b2416583f880b702ec00f805f024606b44668d41003e02ec02f8123035a233405e801b02ee023c011805700a6002406683110e8e07c40b982d100b6030496e86451f063d2c7ac8383041d030606083dd00ae014c26980eb0a62168c401864281d733041ba80891049033601180c3803e0eea060c1ad01ad02f60478485011e00cc05d805f024604940d6801f00ae198c4668c3a8177007c02b84d30ab21574047805f024600bc87384f1090a02ec05e8b930a3102ee047801f00be048c269855d005e439c24284f10ab2015c96585c50a3102de6b480b71ff60e0c7f540b7870e0e147ee4097803e0c444868d37178e1dfc1c0831d12dd023e0538023003e017c02b8123016a049405b80c9011e016c2c3809724ce03040d688cd1f02007c0d688cd01ea284c05d8d2f040e04a205dc01f061e3d2c05d804c812f007c02b84d30b6617542e886630aba439c02f8023073e13c454889a70186025c0bc40c380be015c029800901f5023e064801f016e0c3c02f8125016a048c011839f01b6015c00484d325ce06a406185d50ba24fe4331826b0aba41dc136810f0ae60ee454884c9259e163c4d381f50322177c052871700c6122c0dc844b0206145c36c908f0cd61f3424c8693092213ac04740c380be048c05a80b70192))))) (q (q (q (ReplayFast.packedGroup 6 0x2caa084c2dd25b6042209ace231c42078c00493a905d242640ee8e1d02660ba41a78e1f1c520e0409a41e3a80a02b20eec0092752389a0eac34f09fa006431b83d30c6217cc31381df220d074e3d387410ef9073600482e909ae0fc4541861328a1072e3dc942c815b38440568e2c837f0f4c3d240fd8d364a72056c1bf015a380407e84c905ba38840e587a90e2a063471c92a71cd906360c690dc8397396c0e3816681fb02b40df8e0105ba388426491791cc6398471b850301f9071e00482e5146506fe0df8e2c83870b7495141bf815a38840de800927fe42948b184f705ba0ef43d089bb1c3e2dcc71441bda2f2388a0ddc89f099506ce0048a6480bf1f5c02f41ab85ba140c267875f208e417c528902f08ce0d3c3328a9d060a47e20c6c3d32331060616e85030301062e71782dd0a06411c82f8313080647e20c4d16d1c55060620784a882f7140c8b640ad815a38b20bcc31b251d05ae1a7933882cf140c27e8e66801b0024006416382aa50fa06fc01906461c740b481df005502b605680df1c2104de16e90428207402c0a8819902aa48fc92f86490bae16fa06fc2dd1c42048470080df0f4240440a8815502b6040a083c107204a3252090c5031c5d037e1038e1a815b387406f8121015a04dc700415986463e7209bc1f91c42058c0ac813682cb0d441e591d913dd058e70882dd02661e84808903b1c49056631a80cd0e620ba498786fa824302b406f8e1d1c5a388409081f905ba13f41de8e110f42133c3eb81591376017a0acc00905ce264c9e041219c0238840908136827700640824137803238ac092c3db020904860928e2680bf478c02f40df9c5a38747088e21015a048406f413580121e8c8c7930720463252092c009275218d437d82a714a9048610d91931c45041ea248e2880b3016418940ad815a38b2082d2290bde3c6419d8b30815b02b470882dd020e38847008125020a38ec7218e31081e13f41038a9b0f42411c04a81432036417c2f2937b0619041608284d11c3e103c16e81330f42411c3eb905f0242386a099c4fd1c4d04960928e1c82530cd48f04125824a387c2078e2b1c360f6c0f492e0824b387c08e8e1a8243081c9a48806823b0ef403086fb07a6092c82c410b8e72387a084ce4f1ca638cc0f48c6c820f387471080df9c02037c0828e2105d2397471b84fd040e02540aa815b00622fda082c00909ae426427b8e1f1c36389c7148207069e0e0404a91f502aa040e0188bee81fb07a41038a9a81eb179472840ad815a38b47088e211c020b9c70d8e25040e057406680f51c4d03ee2018a1881eb13f404a40eb82ba025206ec20703d2057454c40ad9c5a387406e80ad1c0238447108e2b05ba0f6c00c80eb0e264a4c81f40eb9c564a9c70d40ad9c5a037471080eb1c3a02b4077ce2105ba389c27e80ef099d02b644d8e151c12397c7308e3703d215e45fb83130d4651e4a1f80ad02e220ca075ce1d01be03aa077c34f217203b601a805681d70b7400485011c463804713801920f6133c817875f0fee2d0206fc89b1c45037600482e71c42033484c8e2d1c3a38a416e8e011c4e38449438afb07a61c443ed8e1b040e46ec0ef85ad0626175c58440d982b6025206bc40f26e5033600490b6818f0b743d4879f037a1ba43ca83d326764aca062c2dd0f5206f437483d32566077c9f740c387b607a49ca93ea81830f4c05ec5d70e5902ee20882050da902e61c3819f26fd02de16e92db0a8d02be02f87708153175c02f4097859e42a204ac2dd02f5024e0ef83d327dd024616e835b26cd023e00480fc80f30c74300406385ba2a6a02fd011225e054202ec57709e9016e88f8bb1109901660dd831080af0024856405380124ea431a85e1246e1bec88384f30afe385c141823d0b9e1964135404da8f22a1c2eb8a7e8047195c576845711bd008616e9375099d007e0a8831b1709007611792308013134c004801f00460e7c263801d0042006c02e83b9062200bc018824300a6013403b808700c6072c06e81750a721564a3c84d9018e025451d8567106220dc41e85370f7d013600e812100460174263805706da01e4010802f0062090c1dc804d003e134c0ba826b031a13643a3829913ae14c40d685a300b6243a02bc07900a60084018805900be32fc995903080a70084011805d00620ee4026805700a6143c03180790c8a023c0e581cf22b5023e029850f00ae018c03c86450042008c02e802f0062090c1dc804d003e134c135818f015e456a03cc2c70121018e010802300ba00bc00e84c70062090c00f83110772016400d805f01b6015c029800909a601dc04381cb056603740ba826b0a72156426c874704da043c96580c70bc20254320866f147620c441b884b103a20f424c813302061b7425f405d8046030c004805900420134011803100ba15dc2be80a905fa165447e8073030101660268023009601e402c80630aee15f4054819106c90166010802300f2024c04b84d900360074263839f003e002426983b90e8e016403b8087038214e42ac80c7012a28ec4188837011e20f204ac0210046136400d839f003e25f44d489c9011f0bfc3b5832480b3008c1dc802100f2024c00f84d3011e00840118079005e0ee404984d900960134487882701220a64163818d11a2016443c809500b723cc221805b009a) (q (ReplayFast.packedGroup 6 0x4da48108ce519c623a40304021873608d436780e3000e1d8482f82230de61b9c7a18351204229d41588f9d067e14041ea83d90746008425b832505822b7c0a7827702fe08540a88b250542088443b421581c6085415082210e6a03a40eb8b7a864b12dc1d1815502ba056c19286fd0f262e2c5c8943f171d10c67a284691e850a3e102828e885f005c0ee44278bae174a212c06302860252211c207173d10860918db5040a1044579441b840a104455a44159d46000c6d0400f9936003c60143ff87a6018433b43fd84063cd21fcd29709d10fde00c878287e7081c15343a5874a330a1f5c01504861a6c0ad831d0586299c34843e38a0a1a2a1efc1071e7d0f7600a8c7e80f3447c8898078879700640ad931f063a46f21b2c41706c90f2620183d31d710eee0838f6487673c8c7b494231ec90ec60ae8106875f34cc7ef8d428207081c08143ad80c23dc2080c10104f90eae6178f3b06ea34d21d2c061197d0e6e01c803d18fd0e660f481c2872713e489b438d829a05421beca4d045d0de600c8f3486eb00440ad814d24090dc600c801519690d96106828e86c3103c96f806086b309c44d8435786720ccc8fb420b9506082c4d3435587e2018219ec0fb263d0cd601d8c948417100c22f820a865b08241004329881e4aa218fd1e1103d0c568b5881e861f07a403142f58c2a38f2171c1e905810a0e1a8904884c7142437d863504c63adc14185310f6a16ac2b1873b0bae138a16ec03500190b161c186b703e345ec34141eb94d645ec05641bf863600649d7870b06563e720dec0fb22b906be01f81dc831700fc9d7417ba1c20892099c347037e436a085c1eb035e167a084c1f900c5024e0498e10820f404480d86570a1605440a781f90332425c8cb856081f7406c11240ef833e0262056c3450eb608da049c0ad1c42024c07782e5057a06cc9ff8e1f0266089c3af90911c4e38a468c838104062a8464a40ef831a38ba056c1bd012702b471080ef020e024c08581091c0639247208e311c8a140c82681e914a208c46cb8063208a417c0fc877723f203ec5f841099c4205ec00c818b05c607c42818a51046604248179215058a0cb45cd41f182ba38e47368e5707b607a417a8a28831700640c5830e8217041c0778093015a38840858e031c923904718850302ba294411282310f2a404482f933723f2365c20192491c7640ec0fc85d11432175c8df8bf0821702b408380ef012638847008e2f0a06119c0c58a510462411482f8e2502ba31b40858adf23f2100c13b815d0a06089c3af8a75044a40442c78a31012a06d40fc81870baa1bfc324871b1e260aaa0c5c4670a060064112822720221d7c53a818b03e21ff416e93371c350b76644815f1a0907c664b87fd02be346a0c5cab306f603b49d3417b877a3884707864f02f63832049c0931c3906260ad8718824317840f883148127041c07780ad1c42024c0908e2f08ce0622049ce0100323884049818a83e3023c559842f0aaa4fa20c5c12103e22942049c18b1c5e119c2f094790bc2048470d8e291c3e1e9404982dc862b10bc9c5430f824a39b2186c33514d5059e01f944e820f3874711810701de059a17fd21520e5079e817822e82cf388470081671c4e08ac3ad822f205e0064174816503cd07be00387c883cf2d0464a826d260d04d60ae81e6820f02b47008107026a388c71082bb1c4a057470f8e2903cf0c6c1c0830906ba48043a2414d84461bca083c0ad01de380409a81070576388a083ce231c4204841179045044a0ba40b2810703ea006470d8e2b029a4a22083c5e105d207d40908165044a406c808810683970fc456741079c3e38a40838f0d22b905368088e1f1c52041c1c0814d039504d6a028e2281df03bc70e40f583960892077ce011c42079c09a80ef01e9042e27e80190e724a1c112822f1c660f4c8089045205e4cdc63691a71b32077c8d98bf281eb006471280f50032042a07ac133276a03d2077c0ef026b04d40f78e0085eb0c6c00c82f506564a6a17ac30702110b8e0928e6483cf02b409a81e71c010b762808a211e1a018a0f8d02f0f6607c216cc2dd10090b5e16e8882858b0b741be42c385ba1f2a160c2dd253d002600490a6857f0b7499042bb80122b7215cc2dd22e10ac616e906885570b742f542a785ba44ca152c2dd26490a7e0049162842b0b7410a421d85ba08720afc00902bd054e16e815285370b74a35429985ba431a14bc2dd15c90a5616e921685230b74343428f85ba45a2146c2dd267d0a2616e9154850f0b74814427f85ba294a13ec2dd204d09d616e925484e70b74525426d8012408a133c0091465097e16e8a7084b70b74587425985ba14ea12bc0092391094e00491c68493002487b424780124412121c2dd0cf908fe16e8678846f0b74340423585ba1a12119c2dd0f5108c616e9046845f0b743cf422b85ba405a113c2dd099d089616e87a084470b7481f400785ba001a10fc009214908660048aaa84230b74354420f8012438a101c0092081080616e8b8283fb0b7482941f58012135a0f3c1ef1c4200640f382dd0266006480b84cf0f4e1d040f8c77d1c4d079e71381e71c5507be0f78e2082db05b401841ef82760f4c1ed80611c5507b62eb859883cf0b7427e83db26c246420f1c31b24ba4c6439d837b0f3a46c48b941dd85ba) (ReplayFast.packedGroup 6 0x46b444d8031005e055405f91d50de61a3435e878b0156376200ec3a3020600f401082350486088c38890110dce007403e8383214607ac2018501079a269c8bc8275235a066c22e839b00462ab46ef419ba146100c1e8845f079a00f41c181eb0a020d74108819b1bea008c6f84275807a090c80882350e22081c8ea8365229240ec0aa91431be501f60108103051e0e8a00ec03d04861a9c11a86bb04ea1d8400d82e909b245e4147838321461fe40f58403087e140427e83cd07a20f9422f91ad098a0cfc1cf848b06a20c9c3aa8b95092a0814055825f003a01f224acddb04ce3762246c0cd1e71122e01e838303d60ba4245819b8ff20e0c01e82430d4e08d435d8205221a02ac14c807d03362f7a147d1ad051d11268bc8dd31f722ab40e68fb688770e141a4428f807a090c80882e908760a3c9c984030626112221dc2e9007a122c0ee43a380420e8c00c848c8747040c01e80210486125425383a31eb246b421d8498894f00f411a8711235a12640e68496893336e41b28f5c892b46b424a8403051e36e224bcdb9155a3d6a24ac3131e85124e1a38b4284230d445a1833f08061d5c1e6902f2571040e010810300321242081c0210422040c7904491a2f23c721aec15d07060c6c1ae84bd2471040e01e82e922f2040c84382671e5112368bc8f32891713f4a2282671b7d0846108801900423c7c78e842b87de06ea20ec42b17f508460108f1f06220c4c1bd841d05c233348ac821082073c740f78f268043040c0108d3a88af103c1d98a228043040c0108485002a34e463f82fd21ba298c1a383d308ad121600c8d3488b70bf486e834707a6087c27b9164826704cc51e4457a5ca4592122c5010f45040e0818021002230d40108103048a006479a8f5308ae0e0c22d8475853e3d9222dc349235a36ea22bc0210206006479a93ff1e89091679181038042040c23a824508b6004414f8c3b08d2115c23fd1ad1b8111d6010810308b63c8414f80111eb230cc1c3834908cb46b46dc445b802200641ec838308d22c7c83a840301b630bc5fd8db488af0e0c58f444d80021a0c936809887671de438a8771202247540a191ba84b30b9c15e410382060964010844d27fe0b9c00c80cd0765115600c8f1c889b142c00c821f1e61040e081802084b30964010444180323cc21ecc0191e65096600c8103048a09621d9c9e31e7109667a593ff1e75091623492c1033e0e1428087590ebe1a3c3dc82590a91040e00c80499e864ffc7994021809234ec081802100923d4c6b883b304890ede0fc900b076306649898561076e0e5a122c2431ec20ec412243b39ea635c48518403046a1c4479182450cae425c9f481f922923d9a122c2430d4e0e0c9e38f6482d75074113414f860650fca3c8155048a17d40b5814e820700840248f531ae2090c8088103075f3d8479183d91ed1040e6b8810282d7509c3c341038706088c0b5850b043e3c8c7b48f3502061f847b1416b848640441d9413d89fa05aa024c021009234e40208243027a0ebc22085e50a0213f46c383b11afd110602092150ef2090c2d385e507a6140403082e3020e06cc0ae844d1ab50b8e6c08d5105c636321d7c041046a1b3c70986f308d20ca46c2815d20760b046a981d701d104f669c8041242a1de409e83af088213dc28084fd1446087c6c384031aba195c9b493e91b11110602085e4875f06cc0208e130e2648543ea87790b4e0f4c03083af1a6904f669c804108d20ca46a24049804200f486790c9046a090c37387130e9e1d84367845508ae428c1c188230ff211a4960813d0092100c2058799067e0d1c2f783d305da2c8c22d8441020e057486d8fc488830ea401e844117522d9a22dc06121b6116c22e8107212e05740fc91491f9111767e3928b1fa5116e7c983b11f1d115e22b803d04860e8c7ac843b8876041a22bc5fb0bfa3d7422b8f2088ab008401e82350d9e43243b0874f08aa428c1c188230ff211a4960813d0092102c3cc833f09ee17bc17683d307520d1c591821f16a23cec79c8b670ae2012c909931283db07b457641038fba1bcc081445588aa00f412190cf0bf617f47908f570c8e4f647ac84571eba041c0aa90f1043e3d6c2898f3288af433c3ee87130de600f4207832908ca0ac222ad0c90ef2433c3e9871301b6110e2848f2108aa3d6c221821f1fbe3cca22ac11d0df618d47ae824b2242441a024c469228d00860108d7100923d4c228c8971ec501260108048889f0b9c13340498a12023c7a240218042012469c92e500820772024c021009111369b48d828093038c69b4021804200f411a905f00922ebc7ab82e7007a2274225c28927b1012601e80070ec201247a192c105ca112615e8f4a80933d0c01e80070ec23d248108f30804300840718f4308920dac02444499e8600f411a905f0b4e0f4c0308f4d26d23cc2223cf2b26d23c72221cf211eba4a9c7ad404991d2436a010c02105ca036c024800c88830c94003876125823dda21dc15d1ea910c61e9878087b305748ea43a385223d52192c3530649085628081dc8043008410a8f3087373f247ca93371bb90b8e0ae82e281df1404077432589fa172a080c101047d0ac6103942323aa412c8dd85c302ae0c82010c021042b036c024805681c70b9c066402188623d141cd8235000e1d8482f802119be))) (q (ReplayFast.packedGroup 6 0x12c2fd827103be09d652783d3020909c6003827d05820a9c0ed878b02ae07fc138818706ee09720cdc025003a024c0cd81d984ae3d4a0cdc01d0126009408185fb16b62d740ec81df149e0f4c08886e7033504463a09061147e18041e181110789066e0ef840d04323d0c10e911b186603240cd41d984323d0c13a86e10dca406c34d90110e220f2c0ec8c33040a119213acb8d043b05f4818421183b2076c0ff8358839b293c8d08acc833b31b47aa41118962122421f83a908e1009600e80250221050e1c1803f020a001c3fc90a30ec20bb43e84111996a32e401f8111197607bc44d8cbe822300fc58b8b190bf60ef40888cb721461fe444b810508160c5c5b381ba82230b9c44e84f7275d009601b8103003a024c2fd814300ca00740498103028608743798037048600940888f371e72057414891d51e7e3cec08387651e61044610e86f3006e001c3a180930bf60d4454e8f1907a6479c0dd81111ec20ebc7a29337249236ea088c03706a23c641e9823f0d32087437383db014204440a08aaf075a3db20a0cc3900c230f2088c3511e320f4c08091ad02824acc0ef80a50146412408880d519d2097ca22414182ba050414c8dbc81433d340308f48804b007404981030286087437980370486009479c80e31e620e0c8518403239a3cd498e840f011336d479f8069185e0eac0ad810680d3450c8d78a1880cb08fc35080070f6e13f41a981850a4609f403481e90501009600e80930206050c01b823f0d421a6400387430ec217ec1a8910f153a3c641e991e7037606740ad80890386009403281df014106ee2fe8445000e1d841c190a3062e0cfc25883bf090e11bc5b19084833b067461d82591861067600e809306a23c641e991e7020604040c2819d1e8a038c7b1419d9e320f4c1ed819d0532050412f419d83060b040ef80a50146044406480d51b6e33a46e0418382aa05048a183f31b8a43c46e14143843a1c4c01b8f3303063d4c0ce81431865067601b823f0d32087437980070e9e056c3d8837507963d5c7ac87651e85060e8e693c31eb6125c0f4842d07e63d720a1c0370bf6050c7a185e50306066e6dc807b840a01ea0c1c21d0dce060c0a381552285060e5ad8b5d043a1bcc01b818502fe060c8a181550582284490281e1033a0f8a0a1c0070ef20b9c9cb919d07a63d6c030889d08963d5a081c01d0126040c22a82e5041e005465941039a66050c0818d32829f293c206836b2431040e7908103029e071c3b28f1d06ba3c7a081c1031e49053e8ac88011461053610f8f1c820734cc08181439e4200fc44b8f2682073c8408188d702863c8c2b885090a1e13642fd814d0b66087c98992371a662d2c78e81991e560f6ca1d870f0e761f3c202840b05f60d3413d414d9a6615c40a68f2d10461d3c346814e829b14240308635053e0f4c29783471e5a3c74a36882282873c8408187651e3d040e699803f2886077206ec0fb104501ee208807a8183015c7a140bd87024d3205cc4e50e5502ae020821480bb0e0451740218416357a00ec05d0032007401091791a690176010801d00ba34e4020917905d202e403e82231abe099c05540b99a720104174807d044607bc05c826725ca207a05cc89b1b0d02ae6ae84fd103d01f61c0850103d5017600e80210156056c0088d3700ba464c69c8041044601f437980b922f2352499b8d5a8173342468591d5018101f617580410022056c11181c303de1bcc05c91d101ba01f421483cd004602f206ec355134e10a46c540b99a1202e40f483551a2903069488d16817b004410a82e280bb008400e80ab00ba34da05cc0411a1607bc689405d913601740088d39008234d40f78d3e815702ac00c801d00420ba405e80b9001a4f442158d5b0efe057495780988173006405c40bd803202e402e8d34817345e46ab40ab803a00840558bcf179a010405c8bd123262f0c12f8bc881732f3c0208bcf00ba226c5e581ef17a501f605c807d0446097c389815d155a360a05ccd091a22345c06e8d148157008400e80db0156107409540aba2f2352c6b28d57008246b4686822303de1c4c6b58aad06aa35b203ecd531a9e34240ae814d23a100760109179003a0fdc010801d22f202ac03e889b007a0dd446b83ab03de3dda055d17900fa00f444d8c2f03de30e203ec03d1866235c1ba8f5880bb226c10f94050a1606ec1f683e125920f9c2c188b6803b00f401081030746007400c805d00fa0e0c8d680bd01560e0c05c820508762bcc20183cd134e03040118fc7209a3f4a060cfcb209a3f5a05cc38305c2375c6ef815d0182100c20f80b926fe0b346ed81990a16195c21a931281830f341e889a70046117c89c8dda817b0e0c01e934f1b6a02ae1f79089079a436c22f8403092501f60108103074600748d691790032110402b93d11b6a10ec79d405d802a006400d803d09b245e403e8383235a02ac060820508762bcc5d38403081206641e683d1134e0f4c1f2845f12c60e7c02e81510de61d34355923914b24db202ec01902aa050c02e889b2862404c7e6405d9faa3f5c05e805c818345e46da40ab87064d3c6da407da2f2006403e91ad0156015c188831327a20dec2148fd50692377a055d1790892374c7dc870d040a10ec0e690cb1f6a3edc059865703d2100c2e680c1079901f68bc8019040e) (q (ReplayFast.packedGroup 6 0x47600e810980323cc40af837080a7012400a801903360072024c09300a6012454085a68093014c03f8093003a012414f8109007205ea084c9711c261c4c90a87d50ef20972029c07f0126014c02084690212182490a85a70cce384c194878b08061c4c08e819307a609c479e81e92292070c0fc8c2f143236d2138c0611a563f420c9c041242a1d0c3b0874f08d21794a2a918c823b010490a876100ba169c1e9811d00c23cec02092150ec2017470986f30cce100c3a1874f0b4e0ef42f283db231a0ad418e806918f9047602092150ec2017470986f30cce100c3c587430e9e18247e68df70bca463418e806918f10426029807f0126007408e850b0212064c9f18f30832711a40c990650806199a0c9c3bd1e9a2d640f483db173215c40c9814d868e236a084c50b08d2023c798814d0ae2018431a8108829b3cc42348041203a3d2208ec11d029a1e3c798414d88d20534280916d222e3d320a6cf4b1efe057c5cc8351198104762c78041023a023c27b80072345047679884691e9614048c287a507a60282029cf3300a6053403f811d01c2046e619815b063a2bbc7ae86570bc24fa42e7840303f244ea029c14d00fe0474799805301c33d6c61981e902b64a62029c053186635cc0ad831d015203147ae4073807200d41de8cb91eb640940f483db00e6092c070915303260d1c31380710c46046c23e407383d200d457c912d0e2605f43a0927100e50476049807f029a18242324053823a014c7ae425d877a110c6b9414d803a0974138814d1e8509c67a182e7011e033427b8f57016e30ca12ecf3300fe024c0018464843b057c66441d9a1ba10c417e407f803a01fc00c81bb802a3c741018cb2833b09b4645419b9e6605ee1018cb8829b057c65c407f812600747908469008201fc175814d1e3e485403a8779112e0f4c22380611e4d053603f82e708d20104066813fa03a3c9a084c3d3234a14ba081c40300d103be0c2835b020101fe78e820319660c940a685091e4d01d659892150bde02b43bc874307820c1430040258822428a00ec01d0126009403a807f0492121203fc07507ba009203ac025003a024c03f807504920b9400a8cb9197a057407780f5857a3302068ccb7197a331426492491986413464540b1997a13240ae878d198501d603a8025002a006400e80b1012501d6081807500fe009400880190002007404985fb01a23ccc07a8f3307060c0c79b8c2f1e7e05740778f3b0a16195c1d8810d08364dfc6da840301924354576840d0b4a008a07ac383081e208c838909d0e961d3c23187110fb61a3415840d186e2009203fc025003a024c03f80d1049203d41c182e5000207d417e84f7027d03d600a8cb881a3009400e809301a2005400c80b1816232d2068c02500220064617801d0126009400c807f0206034400a8cb51e663cfc1c180f50212282c6da4109821a032486a840d07a6077c90684030212286207acf330a0213f479d8f390cae15c491f92370332106c6da80c9081a0acc9e981a881a30ef41818015003216cc1d98207081e4c2492d83c707a6117c65a810d0ce2435492c84391e76250415e407f80ea009400a801d01260b949ff820f196d01d60128019003a024c798821906e1009603f8075004a040c00e809301a20b9469c80bf1a76473446b8403037a3502068c2e505ba0b944b880bf89ee07d2054c40f040e0894054817a81130cec19c907080ff009403a93ff1a6d01ee103822307e61bcc38981e523aa402c825815703ba0a7412e850103421c1c392407580ea009400e8093011201ec03f803f2146100c8e6829f1ec20a447b2407fa78a3d4a03dc08900ea0094081807b017e00fc1c187fd2146090c37984030d4e0a7c03f819f1ede3704068903b23b630ea05fc02501120b9415e82e51eaa3d6416e82908113009403a82e5011200fc1c1921504861e2c353807f033e0af40668f7681130b940fa84f727b2067c1c380f480eb009403a93ff007e001c17280cd0f163d2203ac02500930bac0244025804a01d405f8d35003a024c0cd80891a7634f48e683c923cd022608283d307b634f46a187390111066e00e80930336011402b8d368337040c63f8d3d00760d440ae815904be2f1c8d68d06817f01d40128d35003a024c05f819b04ae34ea0cdcc7f1a7600ec1a8930123cd02fe081801d012604141e983db017e293c0ef8d4300c24b9469f8227045e018c3a087b3040e1df46a240bf8206007408283db07a617ec63f8d4300760194044c0611a7d01d669c8025803a024c01280751e660224058c2571e69022601f87fd000e090c379874f04323cc41c190a310464c74201808880eb00740498025020602c405f87fd0dce09c401f80450376077c0f4810d149e0f4c78c834700ea05f456f815d1ec24f0c7b840bf83b217ec5ad8b5d1eaa057405f81df149e0f4c08886e7043a2b7a05fcf5502ba2d745ad804b033a29ec10c86e1208a1ba47ae8f43045e041c9b887fa81630094081801d0126066c01f8243219608fc34c80070e9e1ff437982710376077c0f4827b14360f2c20191cd186a3d9c20680c901a602fc6dd90f301623da213dc1e904323d149e18f4c837700fc003874f0bf609f40be827b2472286c20191cd21ea0d1c0dd8f1884f7011487a83471e320f4c8f380571e8909c601f87fd0e26) (ReplayFast.packedGroup 6 0x6140d98f26822300d4004407b88aa04e4790807b003a3c7409f8411022201d433d8cb301260d1c051413f9e3e087c173803b050e06140668f2681c33384679844f19e901ee09c80e1027e3c84172801d040632cc00a803b00f602ae123809280f7057423480ab065201ec1214141881e0c7a09fcf1d01c23c8403a8093003a048c6d94075803211a403a41119e3a0054088413980923c9208ec0191e6d01d6020807503264aa2070c01d01c20054008811d0272057c172819d235a2eda09cc11d05ca038400a801d04da32da08ec11d01c1046e10e8f8a81c3038478f8f21003a080c659803b05ca091c0498e1308d243b495493e51e5103f60248f5481c33c74790801d049a007407081ef0125038e02b8f1e81c30d4401d846917322cc41e98f2b00c204fa067c4fd226d014e85f81a08093007402982530091031628081bc81870a6c89540a98076322a029c053003a012402dc0470011014e02983f700b6014c00e80490032000408483711e663cd40869341014643641a3836d02fa3ce427e82730abe02a451e862707023cfc22f81391e75016e22a8053803a0124029805b0282030c79a80db1e66031479881d502b6097c0c840c58bf6057c65a803b00ca038c79c40c38092007406280c302b6011c0708f45063a097465d80cf068e020c54e81df0e7603f420640e182be046c65d40c38092007402380c301c20c7408286c307a60f6c12e83a5019e293c1a381df0105030e0ad82e702be030c08d8cc3011e033427b8cbf04b60d3c94380d90f4e0f4c103851f1989046e173803b06a202fc82440e181b6038465b810507a60284527878b03be1ba442640e18bf600ec1a8806501423c62062cf5302b6074c7a1831d01c22bbc08d8f5d018a35cc31a8061220e0f4c0ef926e83a70b9c0af8cb9011e033427b80b71ead05066178c33042230d408283d307b630f40a084fd0152089c11581d3187d0846618815f176e00ec173939f019a30e202dcf1d00a63c8c0248c2d1e42084400e805b1966097601d83ea80b7048c6d98411201205fc02d425186720ccc8fa4211809200740f7cf1f02030b9c123407b9e5a041c794405380a60074024807b008e015c79a8f311e3a04040eac251225606460918db48203011c02b8f31024608d46da8411040a221c3ba40a3808e033a03dc053003a012410880a3008e015c7a2800d01b601dc03d8cbb021a4d04818807102fa0db40178f63019236ec219820522123d9c0ea8f690436105c4a0407b8bf6012c01d835103de01ec12182ff02aa0eec7b440a38422014c024801d0bf6064408283d307b6028c080806104ba02a48958227045e1d043d981231b7e1df46e2425d853613f46df8cbf0307043486a41019986293c981903101a642f2051c10507b60f4c023800d01b601dc01d835112e20bfc03d822302020a6c37386f303064acc0a881df03f2028c091937701aa1f020c8c21100a600740248047001a015c0c88cb7021a4d04818807102fa0db40178f49019236dc219820522123d340ea8f4f0436104c4a04191809600ec1a893c90142143c0c840a187a60f6c050421180a60074024804700ae3c8c78f8211196604349a0807106da00bc79380c909fa44ac6d942119e46014c088c35100763c6444b83d307b63c9c0308f2a80a73ccc029801d0092011c2fe8f211ea6044465c810d206201c40be8347005e03246dc8411040a2544880817f87a62a4a088c01d0092011c00682110222077c0f48f5b0c6a097488385ab0ee23d742eb87d7081e081c2e0411196ba011c00684d101b617ec0bf81108423012c7ab835b032306140c8411196ba036c7ad83db02221c4c091849682ff17ec31a806107a604443fa86e70e2607ec5c6817f0421097631a8061220e0f4c9848f5c80a70074029804884a30ce4210424d9e3e087e0af8cb28103140404041ef86a200ec08082ff10f63d94a1f8f6280a7011c060404980a6012400e81ef22f20074029804903de0ba4136837083df00541bc82e502c709b465d405380a645e4029804901263d4c020821508e9014e029816301263ccc020800705d21e2c24640ef84ce3cea029c16300a6024c077804100fa07bc44d88d71eed03be0b18093003a0ba413680ef033700e465c40ef9972226c0778f5682c7012479a80930092058c7a9419186e6064446e4163808211440208f23043e058c2b881e903363d9a10fd439275d058e0b182c083371424030863507a64ca4297405380920074029819b27c60c441898f35071e016421484cb08e60fa4252821f05ea454210fc61b27ba188a0cdcf3100a700740498053008201240cd93e30622057c1bd821f113635cc0e181ef197d066e024801d1e8a0ba413688d70335087ea1c8041227a32ea0e1c0070ec20d4453a91d91e31066e7a58cb70a020592057c2e90019014e7998f21009200747a98f432326226c189815f1b723d5c2148cb903220dcc102821b030a0d6c52440498126014c22d804880ff13dc10f40498092004400c8c2f01260124029807f0336007422b84690032000479f8b5106e21dbc8129341015e3cf40f480bd1e76195c0e18f3909fa3fa409b86830f4a018c226848f06960944126837f07ae07ec0ab87348387010c5438391059a0db49fa40af88d2178405e8f3b0cae2bb42e7840303f202bc511419b8092)))) (q (q (ReplayFast.packedGroup 6 0x16602c807d1dc238b47c48205032501f602c80bf02be01f4049405985c201620decf591c523e0c7c0811b0379016602c80be83c7094c05f41e1802e0a0a0eac5390a02505a03ec20900fa036c1898403065a0a549eb872102ca3d7a03ec0db10e23d0478e807d1e65074e8278f3e838b00747af41bd84aa0cb20ddc03d1a7106ce99881908343377c00c8da4833b39cc00a8caa8327095410040bfa32602fa0c8cc2f00223a0a0a4d14b029105ee1b182cc82f309540fe4159840e10920a4d1951ce502fe8bc80bf0256095c061413f802a336a09cc1e705f104d61338f26825f00fc1c293c680a706dc14e826f0452014a094c5031e8104761a786ae823714042818f828223140c7c440bf85ce02fc07681dc821714042818ecc8213140c74a40fda0060b6207ac03b007e31fa077c5031dc503967df822681c3140c7ba40d18a063cba048c0170121031e0e291d681870dc49af40b987c20f9a058c041066902ae17481f48143004c5bc402b802600aa041c629021501f6281846d0c9501d6104827e80e7083c64d4065803a3a1a027c01d1d050126744801d809e012400e82e9002a00648bc80c0809f012400a801900ca031c00e4049809e01247aa801d00ea094c039407b81a600ba03ac075009e0124049804100e601f446b8f6e80eb013c024801d00e60ba40558f4702be010400381dd0f161404070917901863cda039c0a1009f007404182e9048e01ec0588db9009e46b4619404f803601cc049801d01060ba4058826d197200e4027839900e9020e04180b180e6007403b80b905d201ac05840b9803a03440ae807300ca012403b85fd01ca02e4049804700123cd40778f69075e081c3798179012903be09a8f650636057408381e30dc21cec1a8814905f205fc65d40b9808202e2072c15d1e8a03940af82070dee025443d94390eca3d8a072cf451ed2057c9e78cbb287200ec0ee40d180f601946dd407b82ba01cc00e80a704be4cdc378871100f6034407280930072038c65c40e588f22a0c24b40e385d209b2068c08300f701cc99b86f30d7a081437b817d02ba097c03280410076024c03d91cd080602ca03dd031197501ce068807305d201ec0248f211e4a04d415e8f2881a3124403940c787fa32ea03dc07305d200740638019002a046c215807a818f007478f821f00e604e400e8f21027e3c7401d81c301c64f44a2140c3838614040ce40c184da32d2050c06500923d82041c0651ea501ee1368cca80e73c8c032c01d00f60054032807301060004172826d048e024c23480bd01e9020e03d801d00ca00540bd407b80f6020c050806505ca007403b876f016302e402080aa81430194004808300e601941728049003a00d4023921501261d8402e82bd1edd020e07e8065010601ea039c06505ca01ec024801d00e6005413680b101a101ce3b780a100e6019403d801d00ee044405cc15d0582088c0f081e50dce1bcc3d790ed028e28c40a881b503fe068438280b8814301ec03280730107002401a815d058207a403ac4c91eb501ce03282e5009200740398015032501ce00e804900f601947aa8009006a011c0498667080625c42808f4720ca3dba032c0650022006403d8049003a04241ec811d02ba30bc8d68db5040a104499b8425025e04a4379406580ea020c039806500f6007465a80a11e62030c6da80c10082033a060c15d0446090c87680e48143057c00e407581060574039806501421ce403a831b020a024c1e983db074a293c0ef92b30dc21b9c822901b0e82463411740a181060574039806500f602841028003020a413454c809501260f4c0ef84fd04ea0e92050c08300e6019400e80a102be322c8d68bb706461b0c08283d307b60e92050c08302ba0194024801d1b6e32dc02191ad02ee30c400683231161020e0248f3700e6019403d8049014201d40618105012636f41e983db197a3dc40868a4f00c243540ef8f6d186e0d3c04140a1803a01240328cbd02be3d1a039c06500f6012400e80731eaa4cdc3798f331972057c3a6936b1e8501ce032807b009200746dc8f331eaa32e405080491eaa057403d801d02be3d0c18d8aef1eba0ef4091809300e6031c0608f571ae6041c0f186e12541030613182a90df502860ae8cb916ba1dbc0af8f43242a25c411f930d0ff5019603d80490182028401d940720224cdc14c81e90bf63cdc7b8835100064f2403281b28143030401d807b0142485412180ef02ba06fc89a80e581ca0f7c79d40ef81420304024801d1b7a3cdc03a80cf8246024a050c0c10076064405080cf185e3cc416181dd05ce061428080ef1e71033e01d8351019e056461c8c31275e14043b28c3a814300740508f3103764f8c79d41bb818200ec10a40a1803a03040c8803b06a206ec06793e301424f220ddc0c1032206ec23f8351003a1c0c080809283770d447a58501072602844f741b387a601847b64191803a01247a38f3705ce0d440c8819da7c63dba0c8c01d0e0602aa060c07b01fa05740c88205266e097c37b8f330de600d402a874124ba03020c8c0fd00f61194027c15d1e6630cc1918191009e26fc56f805125d5013e0258055009e1a7c42341919e6605641cc82c3068e0d6c76193151eb501ee00e807b05d606ec0c8419384da32f20c8c07b009200747928f21027f080c659803b050e) (q (ReplayFast.packedGroup 6 0x347c17c8e6f00463a1400781d500ae132474781b31d0e0bfc12186a7025d003e02b800f0eca0a7c0d982ed03d9003e74380b303ea003c70080f703aa07d40078e010166477c180400f80ae086400741f5816607b617f81dc83ab008c7428e8727fe07d4741867700ae300c07dc013020903de10e8e8281bb0d9c1fd90da804707d40118e8880db03ec91c40239cde008c74382fb00da0e0c0f684c903aa00fc1c180dd01ed07b617681d586c23a4a07bcead0fc23b2a036ce81000e008c74382fb0a16195c03682ed0c6a283c414861c80db001c036845f26ca092c18a927b040101b632b850b007e0e0c181834522161d642019011076e425a011c1f505e601247378e811d0e0e0c1858e8707060bcc188800703ea195c07b80231d2248fc74186770286004c38791751806100c6ce9097019201b2011c00707063a0c0a180131d2219dc601870f22ea100c0118d9c81ef00fc1c1800705da1a0c11381dd062a1e8c1df874d01ee48e41778eaa80472bb484b80230476075207bc23120ce1eac07b840303d90c4615e82f286173a442118e92857b0b9415e800685e707d417942ff807e3a1a17dc383007e4e9c74a42f99d1207d68bc80591d0a3a0c1748e87000e0e0c01f87e103e900f601e8e1c85eb51046dc411182223d720e1c1c318650bce743803f1d0e3a54a278e8885db3a1c171c4fd1d190b869b593631f550b6e01f8f32856b3d6c15a8f5c85b30d1c81942c582d63c820f8c383007e07c418a42c3806e32e2160c03f0706119c28180ac856b4fbc7aa42b187021e8a154c32b25ad0a9e98186f9149d0a7636780e881432024305908f14ed025e0c792f7012d014616a87e68057077c015402986461a743a0802900a20282074c25508d603a20b4c1690646089c119822f0e821ba43ca930a8537128c1b74299949e1164206429580320054669413f803204fa07fc47705b603fa143c019050d0a460f98610851f170c3eb8224850f004462a428387022a8213ec4670265066e020819a84f7013c7a94275800e3ac2138c0d11e4109be659803b1e41097e08d941684bb1274038425b800e3a12122c791044902f6020846d017901260248e768423109c2cd4007800e3a3a066c31b04bd001e12d8007048a3a0c1748e87019a347c01f93cb0421033674383811d060ba40668e8d0fc200ec03ac26d1935001e122807504b63a540038d1f04ba3a1a131c01304c5001e74182e91d0e09b464d80c300760d44003907284c70c7412fc22520360c2c8e7813884bb00fc1624073807601cc049425b9d1e3a2412d82451b3a104412f8e8684b73a24743850104b609147418e6f04ba097c2018a19024607e468f901f213e04ba12fca211d0509767f18e0084b73a3c1228e8318063a1c1c08619263d09161228e8e84b310b41e84245a2f23a247438501048a05ac68f42459d0e14041c082e5048e024c0208244849b00ec64d424588d21a0a11ac26d193d0786022836927d9070e2818c40837b00ec21741938082384a047c03b275d015e02b8f2127fe015c0478193012606f401d81c31e3a0d4433a8e81003a3cba0dec2e7041e32ca047cecf00af4ffc0278e87009e064c7108129049a0784173801900ae091c01a8d39000e1de40de8f5d272e46741e98f5b046a3d54188808f28a248dc878854d0a4a22ea11ac01d1ebe0a440ee8f5904ce40da0dec1bd08c907860278f32837b08242098235110e1612094c04f1da903b60ac81dc809f4ffc0de804f025203b417381e10236099c9d041e185ce083c06182e7041e089c3fe8057006a011c6a3825d18fd06f61738059009e04a410780ed001a00d465d941f03c104a60c9809281db06f400e81931c0203b427e8501003a3a3c3b28e8c81db0b9c107801d044e0b9c1238d1f01861ff2027c245009e0b9c10780ed0252030c0ee404f809e06f2122c1931c3906f676882e704b6083c0de8117195209140808d24848b0d4417382451dba0af412c8ee284bb0d4433a425b8326384212cc35123362d320c9d3ff04ba064c12c825b003a505c22793a084b3096412ec1931d0d096e0c98ed484b309649c881931a72057c0cd93ae84b3064c799424d80b23d4a122c3850489064e9ff8192847f010c24e84a100e108762348041147a0bcc14641c380b23c8a0c9c1c303260874780819303863a5410e801908d201049698312843f50045d98daa843b05e43ff80591ed5064e0e181930252445a0e1c1c3222e13dc0474211819a3a320fac2671d1907be1338eda83c7140474741d581924bd20e1c0591d1200740dec0591dad06de0db83208327016479a417980b23a2209ac019002e326202cd193280a016208bc03b1951042e01d8cb481ff045c07f40bf82523cca05cc1851cdd01d60858e6a80b302fc129807500b20b9c7908e1b0082096479780b908da3c7480e81348173462405c90dc8213005c0e1407583c6016446b807481c303847aa40b382123a1a03ac0bf20ca100c1738267274201d40598d951b8a05e46e340b3840a089c35e80b280eb3b8c6d38e111dc201d476d4059a2f2016479481e300b202fc1818f1d1c363c8487692030499016602c8dc103c601646e28da7040e36546dc8501040209546e3801d1b39016602c8edd017e094c0de801d1d1d01660f1805880fb013c768405985ce01646b980cd03a9) (ReplayFast.packedGroup 6 0x3a9203cce871daa00747af80b31c4201d403c8f530906079c790826904aa257c0ec40799daa007403c8f20816f0a9476940b3816e01d403f80b301c2021c05f8079283e03c4a1082e703b103c600f815b017e097c03a801b063a2bbc0888279282a0764121817680f3007c0ad805928420c7403c83d3159e04441038579020a1b5203cc01f00b2508418e815b01e201e4082c1e90806269ca0a40e1803e02dc059801100fe009c7688ed5020a3494070804f1dae3b4c0f691e6820b02dc013801f0166004403f8ed11daa03841298ed681c3009c067c07500c20412059c0b3004e39ba05bc2711d020074767407580ea1cfa04ec31d05521a4203ad3a1003a0bb200fc075003e00747408075003e009e00e80271d0d007e27b80ab003d017e15d825e803f507c067806b00ea070c00f80572841007e02f81110166006405b840308220bd40648a19055e07e4109801f01c2041c0aa816f26860e3413581df15720274087819a820f097ca1f93a0803f00640ae8b0505e2007a05bc0b3003202dc070815d06363ae4a2f914507aa1d143a790450f2a1a341388c6d15be13a451881ff036a008a05bc0b32742097c2b8810707b602dc138410784be4e842b88111246e505202fc0fb1ebe02cc2078271040e517c070805f0e1a1dc48258605078d03ee0268270819f0ac403a40b789ee1a240a6895081130064007407580e63b540448ed701de13f476d80751da2018409d8e6e81133b5403982e909fa07ba043c0ef1da901d676a84fd038e3b6a039cedd0a023b52030c3d307b6018476f4047808e021a029c027009a3a54118905f00e63a248cc91f907a610446ce805b1d06014c7f181bd1c02060c64d4073801e0134174807480a73a0c60181b3063a0cbc4304027809a01cc00e80891d12001c59b8303004e14e400780770bf60894118905f016e3a4c083805303f2081484b8d9d0806288c0674053844a4044100805300c502de1188711044a40441038141081e07f48ea91bb2016118c0db828e80a7014c805408985d2013400e800f00eb016c741810900e901ce00e800f0bf6013414d8089016e3a3c832840300b63a340dd805705ce3a0c0d9834f0cce01cc82440b79d1a015c007805b03660a240af824c8113007402b8c030376016402d8e8307fe03ea026c5030a02022400e804d05363a3c3b282ec809b022400e82ed009a022400e800705763a22026c04d0112007412c404d8112046c1de801d000e003c27b82eb07fe041406181b3009a3a4c32b81251d160c6c05b906d02aa450c6ce41258ae24d045438391059a0db431d852e809b001c02692611d15046e00e82e281134e8428181bf1eea0ac40598019009e3d4408d82b9283e04947c3808904860442044c089081e0c347f942b989ee02aa0dfc2b10166006402785031ea20d5c0df424f80b6358a0f2c24f03ca076a158c05b017d08d600c8234854b508400e8eae85373a1400e8f5084fb140c7f1427ba35a4d0413d80a32062070481a931b281107060e481c084f74d0413d9035025a4c6c16382cb059a063c1da905484f70b7c0e0425980b63a0a0b6c2330dd227bc1a3816c846b003c00b82348057056c18e802b109905de0bb88b0809b103c984920d0ee20dec3eb804c848715c491b423b825a40d40518a4f07220a6a111c23f08f5087634b809483cf119c0f34211855a4b620f6c3d303d907d651e91d926dd07b61c1937c83cf11ac71041e38336094c11640a9815236e2085c10b1e650766133825e83af10b43bd418d83ce2daa0bcc0591e3d03e6174800d04b203e40bc4189a69610320bcc25923d62b3a0b1c383070a3ed20a8c0170445027e1a8809e8183030469a410980760422099c05b1a69040e28082b080db0e0c0ee87a305de01b201bccb5006e34d206ec2252022040c18a40b78636195c05b81f9212e173c20185d715ea451205bc1510daa1bac201879507f10196798805b80b602dc00e800f05ca091c700806502f204cc06e821d03c60762099c0b700b600740bc800f05ca091c700806505c6076205bc0b700b6007474240d780860d8c03840b780b6007415e4069803a003a02dd17900b500e600a80390bc9016e5ce8133016e132486e83d327424ffc117879700b63d8c79188751ece07a42cf405b8462417c119868d21ba0f4c11d809300b606348cf8068816f4e8417280b704223df205bd3a127fe04cc17280d71e8a3d4c61a816b016e058c69d40d789924e84117904505ca090c06b818903ae07d413681ec83eb0b9416e827c83af0b947c38c4105ba0e620c4c2e51e423cbc233826d03e9035e117904504f6035c61981891eb5035e06b82310fe208bc3cb816b1a8e2f1c6a18d4508ce075c06c427b858a34ca121cf4d18623c7c0c4c1e9031108ee55190151ebd07b66198f57016e32e20c6c22704761d7c12181ed1b720bf41a3818d2672351a121cf51031a3d0a11dcf451ea605ac69d4211801a00d4108419b833602c4710422d81ea0b0c69c421da01e33a2108cf6304fa3d5a099c0b3001e0b94123864f1d120b94006803502663a1a0ebc1f9054a418431484fb05720f1c30381d70806192410841ed83da08c20fac1d5196507b682f8a0c83ab00ec93b40ff859e03fa0ddc05904f5067602c8336826b045c76a412f826a067207bc0410375008e1168638801f))) (q (ReplayFast.packedGroup 6 0x2342418407108500b6045802f09a2009401985590116048c81a81a7003617542e787c51b622af45c4802c811b024c29c82e905ca0b9c32b855104d2120c203895f13b621c428888c3249a3b9c7388ee903563bb2045c025006640d40d3801b05d20b9c04d82170ada195c0779358803700cc012853900060ba417282e70096006c0458077206a46b46d38439043632144d18941107e0e9c04686ad219a1da405189d50aa2272c51d80b51dca082478140b5803e3b3ca0085910b01028e25d82a3212a194c1c4838b04120604774408ba35a4994019802509a202162738560805f02d40174033a35a00cc07d8033010a009429c800305d20b9c025801b0872086c6428909025601dc17482e70872321441f89410372022c15081a30d5900ce0518127206202dc95f80d3006502de0519031010a049c091802505ca08ec169803081470b9c005810d15d601c2042c2e700160acc042925110260e5a012c003005e032406a8da7004a028c1598a3681470ba417384d1206a4c6c1ca8433076a028c07d9359270211f46428625080e271a012c2e7001e34941ce81ad01a2006406d80b71202038401280e583623bfa070c8d91e15036e06d8ef9070a3bfa06dc38707063c2a068c1ad05ce0e7469282e51de21dfc0b189008133007c0764033813200ca001d1ad0005025600f8094817f28240d44099847a1032023c01f0131000e001804701370ba41738db1017e17441af8432808f0ba417384390436011c068804705d2086c6dd801f05d20b9c21c809b1b923684103801d0402018c6f58231049609540ef905f039a024a04dc40f01c2250400e85e8808f371400f82e904360b9c21c80030136011c7d08eb5040a03ac7f7817101a600b204dc01f05d2036a001c01f05d20b9c07284390436000c6e2809b01b73ea4102821c81370b9c7a78047882225041028f2c8007007c04d800305d20394023821b05ce10e417280d101b603846e48da11ba6081c0b6817f00c503862078941040e372c0c08dd081b7007c17480e517660872068c2e905ce08344cf894081370ba4072804704360b9c21c800f0136250406d80d101c2105c2098f9a81c30ba41738d091b96039c6e640db803e0b9c06d815901c203c420781dd1bc200fc68640f185d236ea070c01f02b20ba4173841708263f6c0d78d6681b7007c17482e501b603846be8ff903163f02070c01f05ca0b9c2088fb91ade062c7f040db85d20b9c6f48d171bfe37bc0b38dec81370ba417380db01c2081c04d8205043e37a468b8b531bfd038617482e701c208348bf8bb31b96039e6e4859d1ba1038617482e71f523e847d88d5302ce3e9a06dc2e905ca0b9c36580d10136081410f8de91a2e37fc0d082c081a30ba417391611b9d000e00f82e90126011c17282e7000601040708e891e6a1fcc7a24047808e04b40238093003a01a417482e505ce034406d8007082a09d206dc2e909a2196c9c08625047e11f2023c069024e01a400e903101b60ba403b85fb05ce039421c800b00364afc078804701ce072400281c1031e14e4903811301fe0a4c08283b9006205d495684d90b1e1f64140889311160c1444240f180d203c41da80a281e301a481892bf01e20416172800b05a2481c07f836e81e340c413581cf0061039617482e70016039407d8105001e40d409382170ada03c432b827b072a4afc96e40f1801603c2082c0fb0016007408380f1820a03c40828330820f1ae417482e7111104160058105022a0972082c2e908f503ee17482e7025a0abc9ac856c81df0b9c07d810481cb066407780e5020b06b408292512061041617482e7055a197410893550ba903be0cc82e701ca03bc07dc0fb04f6049c95f903081f70ba400581a5034e088c13580f18226065ca1540ef85d20b9c00e80e7000e195c0d382170ad9039e1738e8481cb024c06882e905ca009c001804101c23cd46dd815300323a22070c26905d2120c172846912be02ec43840d185d20b9417393bf00063c8c78e8db31d023c7c234801925f9033e00f8b80819b007c9d740bf84721d9a05dc01f1fc502de1748ed680db007c01f806c8167007c07240a1803e218204ec035009901fe00f822e80e7007c11340219a7234cc00f807f04aa11b402080210a72003c692803903fa08ac13f868305561b343f781ff06fe424c05080e68043027402080730166082c010811d1b2102ce00f8d25001e027402080731a8608ac3ad80b3057e4ebc12740b380e635549998d508073007c01c409d803e01cc6a68d7b04aa02746a18137001d027600f8d4d1a4a0a5c0fe8d0f039635e203fc0731a8d01f600f837c80f3007c6f24021a2f2008203ac01f161901ce0348d2480bf007c066404d83ba007e00f805f009a01d407780730eca3b4a00fc05f003e01e4009807c80f3013403f8ed0800736e47908f3300063d4a02fced5009b016c0598503013a01e4026801d017e3c8400f804d02b60c7400e80750176017ca0f40b3809a00740598f5e813b013400e80fb013a0714026409d80ea140c27f8f59089e02da03cc04d003a01e417a404d9d0e0134740407d80fa094400f408785363b4a03ec09d003d01e603f807900fa02fa03cc07901a201cc0438075019e0aec76b40cf803e004c06740d180f202ce0268e81009a0074068407980f201fc05f8ef1003a) (q (ReplayFast.packedGroup 6 0x3b440288027000e007402d877f00f221c407c81d280f3014402d8007005a00dc04c8027003a018e07c8f3e80a3014400d800700b60dc404d40519da23b7400482fd006a0d1c0818ed4807f00d4057402980b20ba411a805b052a0142013c02900b23b4c7a1802701f60192013c059004e03b40828005118500a60878029007e04d40658ca8807f00a407e8c171daa006c692803f0032017e09c8ed0807f3b549f88078805303f40768053004e45e4014805f1e820064620803f0036351a02fc09701c900a6076802900be02348bc805306e202b44d38109080603146604029840a014c0178f5b004e3e1c04b805b016e01cc03180931e7a1aec01481df0312330a044c0d7011103f6076810d021e03f4008804d022e010408cc0051c2104360768ed501fb081406c805281db36e46d380ed00b636d2076c10f019a02a402080e480a301641de80ed00a10376174805b185e091c69a80dd1e6503ce174800d07e22a0c07990d481f701640848cb6815b01647688f310137042c07f408d81f6026c8bc8a83000a117c061800500b20ba412381e3046e02b43ad808d01fa0d4469a83831e6103f602c8cb7070631fa07dcf2100bf45e47998e87003236e402c8f431daa081402f80631eaa077c0ce409b81fa026c049800f22f20ba407d8019021a03dc07f410d84ce043207ec09322f201641748f311e86021c11a80fc821b3b5476d804111d5026e0868093021e006402c81191daa026c769411980320164012811920063d0a08cc01901fe049c0cd8041003630ca087c0591cde014c742410da2f23a0c8bc809301f73b4478e8db5003a025c7a040ef80b23d2407f8eda81db016c75140e5800a024a01fc01d1ebe00fc1c1812481c3480c08840db803201fc822818506b602440a5859701c1025610380948047081c01140d78292006c097406d803601b469240d1800a2ed2065c01500f103260148110814b1d04088402980760542000c0010051026e0208078812f0954082408b954a01fa029ce8700a63a02028ce7700b239d2022c051008901c61ed810e80a300740138e80809f21540264045800a0114097804f195604d407d404f9daa0114027808f1da1013e76a803b008a04bc07d8e72809351640264045808a016c76a804f1da5011602d81191da9002e20880c8800b40c400282c700162b3413083308017002c24e81628017001416382cb031e01441308509056e09247cf82c9058e095c0fb816a800b00140988005001e05f412b810d008a00b410c800b05a20b3c14292ed014a05cc566829907a64bec22f82cd001211ec0348ed51a4a452c76993f10706022c3ab9045028e01c41a383b901de13c4428400b805a0014007817d021a011402481df2106002c16a8241031e0924038852b0289002e02481df000a49440be810d03ee09ac787816303a2002c0f0817a80170864016800f04ae026c1cb82cd093a0cc403480970016083a04dc347001e130c1da805100d2025c76a8d2522964fc406d8a950135014612b814e809308640168257000a4944007810d008a293c206829925f6032c166826b0012083c0b181d109a20ed42ae800b00d2053a005ced51a4a452c00580d11dae050c07240058246006c0868045000a05b4038400584ae01440ef815f02fa0434022816f0092059416683d301ae100403881f3068e0ed41dc8005012e096c00e85f31da1025e285855c809305bc00d805121060a2c0ef810d008a131c0b492bf08c2090415383d307ea01c400d815f02fa095c1a3852b09ea012422f8acd0496025c03980250e9a418438a81db1d363a5c74c82e11b3d025e00e85f322963b546d38eef01da3bca024c09701a601220b4c24902d105be12b80510516053e23d833080a3006c0868a4f081a014409190a924d60b54167818f052209940b740518246006c12b810d00a2058c0b6814e82df095c566849b08f505b626084a30ce5025e01280b70dd2417c0a583c5050d01460288096828b13d401286e9171a21440a2416b949e4864206416986de058a0b2c131003619ca0b1c10d008a01c20acc1291da6191c3af82831da90466172824702a5029608c92ed0149055602c8ed282a704e4692401f803e06f2047c01f011d053600f81f48283007c0c64109803e042209dc01f0a95037600f80dc8273007c0b54137803e07c2096c01f02d104ae00f8244824f007c13140eb803e03aa092c01f03d5047e00f8138823b007c95840ad803e02b2048c01f0121046e00f816481b3007c06c4115803e29d2089c01f0a3d044600f881e821f007c9b74107803e0c1a082c01f052d03fe00f85e481f7007c8f840f1803e0a32077c01f0e7903b600f912a81cf007c2e540e1803e09ca031c01f00c5035600f813681a7007c3d240c9803e419a05fc01f147902de00f8230816b007c11540a3803e148204dc01f0681023600f83428117007c1a24085803e148a03dc01f0c1901de00f820080df007c0fe4033803e0cf2018c135019900be00f830e805b000c1074025803e08ca00dc00304d9002e69282e7073a036c480400389a20094019800300ee021401284d1006600b42ae801b0cba0b94005938500f600c41358175259e15dc2b8836f023e128c03782d3014900b6012801b0cba000c03b80be8007006c019802500060ba40258d25206a022c091802d0cae) (ReplayFast.packedGroup 6 0x180090002014c7374003800a000c0008e6f001e04040af8e871c02008464d835101cd001600380011d11000e00180011d05000e000805b1cdd000600980010006042c002804e8003000c008800b000232cc65c80cd01ea02c406c8205024602a2000c0110016056c006800300420334012807f00e6022c374868d205e00040ef911b00aa28fc00f801500e20f4c8ea82b4801700340028003002200745db8c33013e3102002c011000600140058015800609ba005c00d0022000c00a80b700ae00240cd822d024602a4208800b040a221a00ac01100060012006c00d000e3cd40018022800b008402640038022016c00a80030022007400b8f41016e001482f8e1d08d606542018011003a02d43f78f411e3a218c03b807b03f219242ea40178022007400a80250da6006400185b3000a024c07880270036351c699801701d1009e008801d004e3d7c62080410165009e00880b720be00943748073202a0f4c1ed80270166037c426804103be0ad2013c0b50eb601ac6198b07008240840144015800e3cd400180070032009400a8c350036001416b4015800e009434686e900e62d8c0258011003a01ac06c911b109a4a0c13b81b504420a8434587011e46061c10281e9025a36ec7b38f61005604840044003800e000c7b480731e6a00647a98015186a006c3fe8d3a802b001c00880250d1a056c8ea8f228007004400e80031e823e2400c80731ebe3cbc3fe82071a8e036401740038006004400a8f5d1e4201bc12a80e4802b09f4072400380963cfc05b905f002a000c0608f3305b6059c8fc93a72232002200ac011004a1a34617815b23aa3c72009c05b002300440138013168a01ac0228ee3002a3b54014c0b720be466433a93a723f2123c25b83a1087a1ccc3b192230099005600a8027800e3b5c7678e11004e02dc14e80411da9009e7718ed50126116c23480111db63b4403080d2802b3b5400281168027001c76b4011800e3b5400a8edd025200240098ed11dae01cc3af828300ba32a47088203005a4fc40088214802b004c7688ed5002a001c09480091dae004c768846702ce075401c8d24802b0a7c7714013800e3b540098ca91dae02ec08c401385d6022405c8159002600241ad8073016a009403e80a10d4a1e9c37480a3028e08a4063806702c1004e1ad8141016a009403e80a10f4e1ba405181470452031a008c01101a100267428009196e00540248f4280133b4c02d800700123ac40098ea280130024072401380e6003c757801b1812004c00281931c09008e65d808f1ea5008602d80c2802f03dca07400d800e016c76b40099e8604747984007800e005c01880b50eb60024790813d02723c72004c027004600a4034810f05d2016c0068035013200f400c8062800f005c0188023000e008468c8009000a12ba004c10f006200a400b8023004a1ba469980270042346488d8bc7005a31fc00480dc802f05e402c802900ca009c00b8acf07a610b402c80870062043c4d38f4d03d2020c7a14017804600a403480168063001c02c8f490046001c69f8007026e3d5a014c0591da6008c69281371da9008e02c80e3004600c40148c9b1d0a002412c402981c6008c01b803301fe00a201bc05b06e100ce0718253033500a602c802300ca01640718cb700620d6c0118029008605347a14031800e3a340718007197e00547ab803b01dd008e071917900460552017c01b1881008e0038edb1da20024654401780b23d3c0178e848013002406480db1d0d002600483d30121002600b835b0012029417b400986b6008c3138031001202140c28e908063008c313831d06b60f3c0048085030a127c00380ab0c261434240808d01e6300a011c00902221d7c01880231d2100c618d831d06b6038402c83cf079a117c08a8f55022616a42298437012603cc61940098f4e02d2003c007001201647428f31003201cc7a1811b0ffa32dc0718d36805f02dc388802700b2081c825802f01b2230c7a680f31861001e087800711360aec79480091e3a3cbc79080bd01020e0470d8cb3006600b461640078576001a011c03f0199001e0188009006e001c035815d01d6011c012807f03fe1dfc374879500320c6c083807518da051c274843d036a008a01bc037000e009c05383bd1ede01ac79b805f1a7900c60048ed10062049c60b40319daa01b4018404380b2516a004c0590012016c769400980b63b540a9889b001200d47718ed504a6384423682d9017d00e61018ca8800f00e400382e9001a00d40219179013204fc0264039806e01440038253004e2b3c1e9842d00b60254174826d134e00e403c40959c4a041c70e4079803a1c8406a8cc280a3009c567805107de3b42028c037004e2b3c1e982e91db2014400b826d1951014618d811e806f01440038037003200fc07f405f833e0e1c0398025016a033c023812b0e9a1c543dd820703fe07ec0ab866f1f860c2409d8319097210643c4872920d6203c0f2860e80a300dc76e800700323b5402893f1009901460188ed50702006c0198c16807b0ba404e800c806f001c0288037007a3b4460b8203002204d4026403d80a2001c03c805b185e056c01e8f3d03d2022a01ec01d02b6009c0eb80951e7d00de02f813300a2017c03c805b01fe00f4002803680f3016c0c8405f9a4a017c76a4051a2f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41628 : (runProg 6 (evenMask 217) (s41628,get4 s41628 0) p41628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h72 h73 h74 h79 h82 h83 h85 h89 h100 h101 h111 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have good : Claims4 f s41628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7828,(R u1 Z4 1)⟩,⟨Z1372,(R Z4785 u72 72),Z1372,Z1372⟩,⟨Z2183,(R (R Z6793 u82 82) u83 83),Z2183,Z2183⟩,⟨Z3115,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z341 79),Z4146,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1535 32),Z5692,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2345 u101 101) u111 111),Z6894,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3321,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z671,Z4392,Z671,Z671⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5977 u83 83),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u49 Z2693 49),Z7032,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3531,(R Z7602 u83 83),Z3531,Z3531⟩⟩,⟨⟨Z1108,(R Z4577 u100 100),Z1108,Z1108⟩,⟨Z1989,Z6536,Z1989,Z1989⟩,⟨Z2882,Z7159,Z2882,Z2882⟩,⟨Z3718,(R (R Z7683 u21 21) u85 85),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z160,(R Z3986 u72 72),Z160,Z160⟩,⟨(R u32 Z1414 32),Z5137,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,(R Z6811 u83 83),Z2219,Z2219⟩,⟨Z3155,(R (R (R Z7426 u21 21) u85 85) u101 101),Z3155,Z3155⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4186,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1577 32),Z5749,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R (R Z6951 u82 82) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R (R Z7521 u82 82) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z721 u80 80),Z4434,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1830,(R (R Z6121 u21 21) u85 85),Z1830,Z1830⟩,⟨(R Z2757 u50 50),(R Z7091 u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3589,(R (R (R (R Z7635 u21 21) u85 85) u89 89) u101 101),Z3589,Z3589⟩⟩,⟨⟨(R Z1172 u21 21),Z4626,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2032 48),Z6656,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,(R Z7311 u82 82),Z2984,Z2984⟩,⟨Z3767,(R Z7703 u89 89),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4030 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1452 96),Z5414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3205,Z7447,Z3205,Z3205⟩⟩,⟨⟨(R Z587 u10 10),Z4294,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1634 32),(R Z5787 u100 100),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2477 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3432,(R Z7546 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z894,Z4492,Z894,Z894⟩,⟨Z1894,(R Z6399 u82 82),Z1894,Z1894⟩,⟨Z2796,(R (R Z7114 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3639,(R (R Z7651 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u32 Z1216 32),Z4666,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2105 u9 9),Z6729,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7339 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3827,Z7752,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z265,(R Z4082 u100 100),Z265,Z265⟩,⟨Z1508,(R Z5543 u100 100),Z1508,Z1508⟩,⟨Z2302,Z6852,Z2302,Z2302⟩,⟨(R Z3260 u111 111),Z7471,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z638,Z4342,Z638,Z638⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5833,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2648,Z7003,Z2648,Z2648⟩,⟨Z3489,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z998,Z4538,Z998,Z998⟩,⟨Z1962,(R (R Z6465 u21 21) u85 85),Z1962,Z1962⟩,⟨(R Z2839 u115 115),Z7135,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3670,(R (R Z7667 u21 21) u85 85),Z3670,Z3670⟩⟩,⟨⟨Z1309,Z4706,Z1309,Z1309⟩,⟨Z2164,Z6770,Z2164,Z2164⟩,⟨Z3080,(R Z7362 u101 101),Z3080,Z3080⟩,⟨Z3860,(R Z7774 u101 101),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1376,(R Z4900 u72 72),Z1376,Z1376⟩,⟨Z2198,(R Z6797 u82 82),Z2198,Z2198⟩,⟨(R Z3128 u57 57),(R Z7404 u82 82),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z354,Z4158,Z354,Z354⟩,⟨(R u96 Z1549 96),Z5707,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z6917,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z695,Z4400,Z695,Z695⟩,⟨(R (R Z1788 u3 3) u51 51),Z5992,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2712 113),(R Z7057 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3542,(R (R Z7607 u83 83) u101 101),Z3542,Z3542⟩⟩,⟨⟨Z1137,(R Z4586 u100 100),Z1137,Z1137⟩,⟨Z2001,(R Z6572 u101 101),Z2001,Z2001⟩,⟨Z2890,Z7164,Z2890,Z2890⟩,⟨Z3724,(R (R Z7687 u21 21) u85 85),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z3996 u72 72),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1424 32),Z5164,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,(R Z6815 u83 83),Z2229,Z2229⟩,⟨Z3163,(R (R Z7430 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z522,Z4262,Z522,Z522⟩,⟨(R u96 (R u79 Z1601 79) 96),(R Z5759 u100 100),(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,(R Z7526 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z767 79),Z4450,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1873,(R (R Z6245 u21 21) u85 85),Z1873,Z1873⟩,⟨Z2775,(R Z7098 u83 83),Z2775,Z2775⟩,⟨Z3613,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4634,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2041 48),Z6675,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7323 u83 83),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3774,(R Z7716 u89 89),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R Z4038 u72 72),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1463,Z5445,Z1463,Z1463⟩,⟨(R u48 Z2255 48),(R Z6833 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z7452,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z593 74),Z4302,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1644 96),Z5795,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R Z6982 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R Z7555 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z907 u50 50),Z4502,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1925,(R Z6425 u83 83),Z1925,Z1925⟩,⟨(R Z2810 u51 51),(R Z7118 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3645,(R (R Z7655 u21 21) u85 85),Z3645,Z3645⟩⟩,⟨⟨(R u96 Z1229 96),Z4678,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R Z6737 u89 89),Z2110,Z2110⟩,⟨Z3035,(R Z7344 u89 89),Z3035,Z3035⟩,⟨Z3831,Z7756,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z272,Z4098,Z272,Z272⟩,⟨(R (R Z1517 u85 85) u89 89),Z5562,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2313,(R Z6860 u101 101),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7483,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z644 u9 9) u15 15),Z4354,(R (R Z644 u9 9) u15 15),(R (R Z644 u9 9) u15 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7009 u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3496,(R (R Z7581 u83 83) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z1005,Z4550,Z1005,Z1005⟩,⟨Z1968,(R (R Z6472 u21 21) u85 85),Z1968,Z1968⟩,⟨Z2862,Z7139,Z2862,Z2862⟩,⟨Z3680,(R (R Z7671 u21 21) u85 85),Z3680,Z3680⟩⟩,⟨⟨Z1316,Z4716,Z1316,Z1316⟩,⟨Z2168,Z6776,Z2168,Z2168⟩,⟨Z3087,Z7368,Z3087,Z3087⟩,⟨Z3864,Z7781,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1385,Z4938,Z1385,Z1385⟩,⟨Z2204,(R Z6801 u82 82),Z2204,Z2204⟩,⟨Z3135,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z378,Z4166,Z378,Z378⟩,⟨(R u96 Z1559 96),(R Z5716 u100 100),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z6927,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u74 Z704 74),Z4408,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z6012,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2742,Z7062,Z2742,Z2742⟩,⟨Z3559,(R Z7616 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4602,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2013,Z6587,Z2013,Z2013⟩,⟨Z2958,Z7169,Z2958,Z2958⟩,⟨Z3758,(R Z7692 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z4010 u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u32 Z1431 32),Z5368,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2236 u111 111),(R (R Z6820 u21 21) u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3182,(R Z7434 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4276 u100 100),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R Z5774 u100 100),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z6969 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z7532 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z4466,(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1880,Z6348,Z1880,Z1880⟩,⟨(R Z2782 u114 114),(R Z7104 u83 83),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3617,(R (R Z7643 u21 21) u85 85),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4644,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z6708,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),(R Z7330 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3806,(R Z7732 u89 89),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z251,Z4050,Z251,Z251⟩,⟨Z1478,Z5476,Z1478,Z1478⟩,⟨(R u112 Z2269 112),Z6839,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,Z7456,Z3234,Z3234⟩⟩,⟨⟨Z601,Z4314,Z601,Z601⟩,⟨(R u96 Z1649 96),Z5809,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2516 113),(R Z6990 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3447,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z4513 u100 100),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1931,(R (R Z6455 u21 21) u85 85),Z1931,Z1931⟩,⟨Z2822,(R Z7124 u89 89),Z2822,Z2822⟩,⟨Z3654,(R (R Z7659 u21 21) u85 85),Z3654,Z3654⟩⟩,⟨⟨(R u96 Z1242 96),Z4688,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6742,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7352 u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z3847,Z7761,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4114,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R u32 Z1521 32),Z5597,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,Z6869,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z652,Z4366,Z652,Z652⟩,⟨Z1727,Z5865,Z1727,Z1727⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),Z7017,(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3503,(R (R Z7589 u83 83) u101 101),Z3503,Z3503⟩⟩,⟨⟨Z1035,(R Z4560 u100 100),Z1035,Z1035⟩,⟨(R Z1972 u101 101),(R (R Z6484 u21 21) u85 85),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2867,(R Z7145 u101 101),Z2867,Z2867⟩,⟨Z3699,(R (R Z7675 u21 21) u85 85),Z3699,Z3699⟩⟩,⟨⟨(R Z1333 u10 10),Z4722,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2172 74),Z6783,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3094,Z7384,Z3094,Z3094⟩,⟨Z3870,Z7792,Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3974 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5028,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2212,(R (R Z6807 u83 83) u89 89),Z2212,Z2212⟩,⟨Z3151,(R Z7422 u83 83),Z3151,Z3151⟩⟩,⟨⟨(R u74 Z501 74),Z4174,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1572,Z5728,Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R (R Z6946 u82 82) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,(R (R Z7513 u82 82) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z714 74),Z4418,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1820,(R (R Z6055 u21 21) u85 85),Z1820,Z1820⟩,⟨Z2749,(R (R Z7070 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3564,(R Z7629 u83 83),Z3564,Z3564⟩⟩,⟨⟨Z1148,Z4614,Z1148,Z1148⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6620 u101 101),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7298,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3762,(R (R Z7697 u89 89) u101 101),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4020 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1445 96),(R Z5381 u100 100),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2241 u111 111),(R (R Z6824 u21 21) u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3191,(R Z7443 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z548,Z4286,Z548,Z548⟩,⟨(R u32 Z1629 32),(R Z5781 u100 100),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6974 u21 21) u85 85) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R (R Z7539 u82 82) u101 101),Z3424,Z3424⟩⟩,⟨⟨Z830,Z4482,Z830,Z830⟩,⟨Z1887,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1887,Z1887⟩,⟨Z2787,(R (R (R Z7110 u21 21) u85 85) u101 101),Z2787,Z2787⟩,⟨Z3632,(R (R Z7647 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨(R u32 Z1209 32),Z4658,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R Z6720 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,(R (R (R Z7335 u21 21) u85 85) u101 101),Z3009,Z3009⟩,⟨Z3820,Z7739,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z261,Z4070,Z261,Z261⟩,⟨(R Z1488 u21 21),Z5505,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2281 112),Z6843,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,(R Z7465 u101 101),Z3250,Z3250⟩⟩,⟨⟨(R Z616 u80 80),(R Z4330 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1656 96),Z5814,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2628,Z6998,Z2628,Z2628⟩,⟨Z3455,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z991,Z4526,Z991,Z991⟩,⟨Z1942,(R (R Z6460 u21 21) u85 85),Z1942,Z1942⟩,⟨(R Z2834 u115 115),(R Z7129 u101 101),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3663,(R (R (R Z7663 u21 21) u85 85) u101 101),Z3663,Z3663⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z4694,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2141,(R Z6765 u82 82),Z2141,Z2141⟩,⟨Z3054,Z7357,Z3054,Z3054⟩,⟨Z3854,Z7768,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z310,Z4134,Z310,Z310⟩,⟨(R u32 Z1531 32),Z5662,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z6874,Z2340,Z2340⟩,⟨Z3317,(R (R Z7497 u82 82) u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z4382 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u50 50),Z5871,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u49 Z2682 49),Z7027,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3510,(R (R Z7597 u83 83) u101 101),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z4568 u100 100),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1976,(R (R Z6492 u21 21) u85 85),Z1976,Z1976⟩,⟨Z2873,(R Z7150 u101 101),Z2873,Z2873⟩,⟨Z3706,(R (R Z7679 u21 21) u85 85),Z3706,Z3706⟩⟩,⟨⟨Z1360,(R Z4736 u72 72),Z1360,Z1360⟩,⟨Z2179,Z6787,Z2179,Z2179⟩,⟨Z3104,Z7392,Z3104,Z3104⟩,⟨Z3874,(R Z7801 u101 101),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1373,(R Z4791 u72 72),Z1373,Z1373⟩,⟨Z2189,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2189,Z2189⟩,⟨Z3121,(R Z7401 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z342,(R Z4150 u100 100),Z342,Z342⟩,⟨(R u96 Z1546 96),Z5701,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2347 u101 101) u111 111),Z6896,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3322,(R (R (R Z7502 u21 21) u82 82) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R Z692 u10 10),Z4394,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1765,(R Z5979 u83 83),Z1765,Z1765⟩,⟨(R u49 Z2698 49),Z7034,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3534,(R Z7603 u83 83),Z3534,Z3534⟩⟩,⟨⟨Z1112,(R Z4578 u100 100),Z1112,Z1112⟩,⟨Z1990,Z6548,Z1990,Z1990⟩,⟨Z2885,Z7160,Z2885,Z2885⟩,⟨Z3719,(R (R Z7684 u21 21) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z161,(R Z3988 u72 72),Z161,Z161⟩,⟨(R u32 Z1418 32),Z5146,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,(R Z6812 u83 83),Z2223,Z2223⟩,⟨(R Z3156 u121 121),(R (R Z7427 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4254,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1579 32),Z5750,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R Z6953 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R Z7522 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z761 79),Z4438,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1834,(R (R Z6124 u21 21) u85 85),Z1834,Z1834⟩,⟨(R Z2759 u50 50),(R Z7093 u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3591,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3591,Z3591⟩⟩,⟨⟨Z1173,Z4628,Z1173,Z1173⟩,⟨(R u48 Z2035 48),Z6664,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R Z7314 u82 82),Z2985,Z2985⟩,⟨Z3769,(R (R Z7707 u89 89) u101 101),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4032 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1456 96),Z5416,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z6829 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,Z7448,Z3207,Z3207⟩⟩,⟨⟨(R Z588 u10 10),Z4296,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1639 32),(R Z5788 u100 100),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2478 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3433,(R Z7547 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z897,Z4494,Z897,Z897⟩,⟨Z1896,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1896,Z1896⟩,⟨Z2797,(R (R Z7115 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3641,(R (R (R Z7652 u21 21) u85 85) u101 101),Z3641,Z3641⟩⟩,⟨⟨(R u32 Z1218 32),Z4670,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6732,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7340 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3828,Z7753,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z267,Z4086,Z267,Z267⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5547 u100 100),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2306,(R Z6857 u101 101),Z2306,Z2306⟩,⟨(R Z3261 u111 111),Z7473,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z640 u9 9) u15 15),Z4346,(R (R Z640 u9 9) u15 15),(R (R Z640 u9 9) u15 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5836,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7004,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3491,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z999,Z4540,Z999,Z999⟩,⟨Z1963,(R (R Z6467 u21 21) u85 85),Z1963,Z1963⟩,⟨Z2840,Z7136,Z2840,Z2840⟩,⟨Z3672,(R (R Z7668 u21 21) u85 85),Z3672,Z3672⟩⟩,⟨⟨Z1311,Z4709,Z1311,Z1311⟩,⟨Z2165,Z6772,Z2165,Z2165⟩,⟨Z3081,Z7363,Z3081,Z3081⟩,⟨Z3861,(R Z7775 u101 101),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1378,Z4910,Z1378,Z1378⟩,⟨Z2200,(R (R Z6798 u82 82) u101 101),Z2200,Z2200⟩,⟨(R Z3130 u57 57),(R Z7406 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z374,Z4160,Z374,Z374⟩,⟨(R u96 Z1556 96),(R Z5712 u100 100),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R (R Z6920 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R Z697 u10 10),Z4402,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5996,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2718 113),Z7058,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3553,(R (R Z7608 u83 83) u101 101),Z3553,Z3553⟩⟩,⟨⟨Z1141,Z4590,Z1141,Z1141⟩,⟨Z2002,Z6579,Z2002,Z2002⟩,⟨Z2891,Z7165,Z2891,Z2891⟩,⟨Z3733,(R Z7688 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z3998 u72 72),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1425 32),Z5176,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,(R Z6816 u83 83),Z2230,Z2230⟩,⟨Z3179,(R (R Z7431 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u15 15),Z4266,(R (R (R Z533 u3 3) u9 9) u15 15),(R (R (R Z533 u3 3) u9 9) u15 15)⟩,⟨(R u96 Z1602 96),(R Z5760 u100 100),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),(R Z6961 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z7528 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z4454,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1874,Z6284,Z1874,Z1874⟩,⟨Z2776,(R (R Z7099 u83 83) u101 101),Z2776,Z2776⟩,⟨Z3614,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4636,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),Z6680,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7325 u83 83),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3793,(R Z7720 u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z247,(R Z4042 u72 72),Z247,Z247⟩,⟨Z1466,Z5453,Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R Z6835 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3222,(R Z7453 u101 101),Z3222,Z3222⟩⟩,⟨⟨(R u74 Z594 74),Z4306,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1645 96),Z5800,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R Z6983 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3439,(R Z7559 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z908 u50 50),Z4506,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1927,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1927,Z1927⟩,⟨(R Z2813 u51 51),(R Z7119 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3647,(R (R Z7656 u21 21) u85 85),Z3647,Z3647⟩⟩,⟨⟨(R u96 Z1232 96),Z4680,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2130 u121 121),Z6738,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3044,(R (R Z7345 u89 89) u101 101),Z3044,Z3044⟩,⟨Z3832,Z7757,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z283,Z4102,Z283,Z283⟩,⟨(R (R Z1518 u85 85) u89 89),Z5563,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2314,Z6863,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7485,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u79 Z646 79),Z4358,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨Z2672,(R Z7011 u101 101),Z2672,Z2672⟩,⟨Z3498,(R (R Z7582 u83 83) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z1014,(R Z4554 u100 100),Z1014,Z1014⟩,⟨Z1969,(R (R Z6476 u21 21) u85 85),Z1969,Z1969⟩,⟨Z2864,Z7140,Z2864,Z2864⟩,⟨Z3683,(R (R Z7672 u21 21) u85 85),Z3683,Z3683⟩⟩,⟨⟨Z1322,Z4718,Z1322,Z1322⟩,⟨(R u74 Z2169 74),Z6777,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3088,Z7369,Z3088,Z3088⟩,⟨Z3866,Z7783,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1396,Z4944,Z1396,Z1396⟩,⟨Z2205,(R Z6802 u82 82),Z2205,Z2205⟩,⟨Z3139,(R (R Z7415 u83 83) u101 101),Z3139,Z3139⟩⟩,⟨⟨Z379,Z4168,Z379,Z379⟩,⟨(R u96 Z1560 96),Z5721,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z6930,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z705,Z4410,Z705,Z705⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z6020,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2743,Z7063,Z2743,Z2743⟩,⟨Z3560,(R Z7617 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R Z1145 u85 85),Z4605,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2022,(R Z6604 u101 101),Z2022,Z2022⟩,⟨Z2959,Z7170,Z2959,Z2959⟩,⟨Z3759,(R Z7693 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z4012 u72 72) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1432 32),Z5371,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2237 u111 111),(R (R (R Z6821 u21 21) u85 85) u101 101),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3184,(R Z7435 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),Z4278,(R (R (R Z538 u3 3) u9 9) u15 15),(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1606 79) 96),(R Z5777 u100 100),(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,(R Z7533 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4470,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1881,(R (R Z6349 u82 82) u83 83),Z1881,Z1881⟩,⟨(R Z2783 u114 114),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3618,(R (R (R Z7644 u21 21) u85 85) u101 101),Z3618,Z3618⟩⟩,⟨⟨Z1201,Z4646,Z1201,Z1201⟩,⟨(R u48 Z2050 48),(R Z6717 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2999,Z2999⟩,⟨Z3810,Z7735,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z255,Z4058,Z255,Z255⟩,⟨Z1479,Z5480,Z1479,Z1479⟩,⟨(R u112 Z2274 112),(R Z6840 u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,Z7458,Z3235,Z3235⟩⟩,⟨⟨(R u74 Z605 74),Z4318,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1651 96),Z5810,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2517 113),Z6992,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3449,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z4514 u100 100),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1934,(R (R Z6456 u21 21) u85 85),Z1934,Z1934⟩,⟨Z2823,(R Z7126 u89 89),Z2823,Z2823⟩,⟨Z3656,(R (R (R Z7660 u21 21) u85 85) u101 101),Z3656,Z3656⟩⟩,⟨⟨(R u96 Z1245 96),Z4690,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z6743,Z2136,Z2136⟩,⟨(R Z3050 u115 115),Z7353,(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3848,Z7763,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4126,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u32 Z1522 32),Z5606,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z6870,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7491 u82 82) u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z653,Z4370,Z653,Z653⟩,⟨Z1730,Z5866,Z1730,Z1730⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),Z7022,(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3505,(R Z7590 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z4562 u100 100),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1973 u101 101),(R (R Z6485 u21 21) u85 85),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2869,(R Z7146 u101 101),Z2869,Z2869⟩,⟨Z3701,(R (R Z7676 u21 21) u85 85),Z3701,Z3701⟩⟩,⟨⟨(R u74 Z1349 74),Z4726,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2176,Z6784,Z2176,Z2176⟩,⟨Z3099,Z7385,Z3099,Z3099⟩,⟨Z3871,Z7795,Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3976 u72 72),Z141,Z141⟩,⟨(R (R Z1410 u83 83) u89 89),Z5053,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2214,(R Z6808 u83 83),Z2214,Z2214⟩,⟨(R Z3152 u121 121),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4178,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1573 32),Z5743,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,(R (R Z7515 u82 82) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z715 74),Z4422,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1821,(R (R Z6056 u21 21) u85 85),Z1821,Z1821⟩,⟨Z2750,Z7076,Z2750,Z2750⟩,⟨Z3566,(R Z7632 u83 83),Z3566,Z3566⟩⟩,⟨⟨Z1154,Z4618,Z1154,Z1154⟩,⟨(R Z2028 u111 111),Z6632,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7307 u82 82) u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3763,(R Z7698 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4022 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1446 96),Z5389,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R (R Z6825 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3192,Z7444,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z557 79),Z4288,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1631 32),(R Z5782 u100 100),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,(R (R Z7541 u82 82) u101 101),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4484,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1891,(R Z6365 u82 82),Z1891,Z1891⟩,⟨Z2789,(R (R Z7111 u21 21) u85 85),Z2789,Z2789⟩,⟨Z3633,(R (R Z7648 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨(R u32 Z1210 32),Z4660,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6721,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨Z3018,(R (R Z7336 u21 21) u85 85),Z3018,Z3018⟩,⟨Z3821,(R Z7741 u101 101),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z262,Z4074,Z262,Z262⟩,⟨Z1489,Z5506,Z1489,Z1489⟩,⟨(R u112 Z2287 112),Z6844,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,(R Z7467 u101 101),Z3252,Z3252⟩⟩,⟨⟨Z618,Z4334,Z618,Z618⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5815,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2645,Z6999,Z2645,Z2645⟩,⟨Z3456,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z992,Z4530,Z992,Z992⟩,⟨Z1943,(R (R (R Z6461 u21 21) u85 85) u101 101),Z1943,Z1943⟩,⟨(R Z2835 u115 115),Z7131,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3665,(R (R (R Z7664 u21 21) u85 85) u101 101),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z4696,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2144,(R Z6766 u83 83),Z2144,Z2144⟩,⟨Z3075,Z7358,Z3075,Z3075⟩,⟨Z3855,(R Z7769 u101 101),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z316,Z4136,Z316,Z316⟩,⟨(R u32 Z1532 32),(R Z5671 u100 100),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2342 u101 101) u111 111),Z6876,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3318,(R (R Z7498 u82 82) u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4384 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u50 50),Z5872,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u49 Z2686 49),Z7028,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3514,(R Z7598 u83 83),Z3514,Z3514⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4570 u100 100),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1977,(R Z6499 u89 89),Z1977,Z1977⟩,⟨Z2876,(R Z7151 u101 101),Z2876,Z2876⟩,⟨Z3708,(R (R Z7680 u21 21) u85 85),Z3708,Z3708⟩⟩,⟨⟨Z1362,(R Z4738 u72 72),Z1362,Z1362⟩,⟨(R u74 Z2180 74),Z6790,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3105,Z7393,Z3105,Z3105⟩,⟨Z3875,(R Z7804 u101 101),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1374,(R Z4848 u72 72),Z1374,Z1374⟩,⟨Z2191,(R (R Z6795 u82 82) u89 89),Z2191,Z2191⟩,⟨Z3125,(R Z7402 u82 82),Z3125,Z3125⟩⟩,⟨⟨(R u79 Z346 79),(R Z4152 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1547 96),Z5704,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,Z6897,Z2348,Z2348⟩,⟨Z3323,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z693 u10 10),Z4396,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1770,(R (R Z5981 u21 21) u85 85),Z1770,Z1770⟩,⟨(R Z2705 u21 21),Z7053,(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3536,(R Z7604 u83 83),Z3536,Z3536⟩⟩,⟨⟨Z1114,(R Z4582 u100 100),Z1114,Z1114⟩,⟨Z1993,Z6552,Z1993,Z1993⟩,⟨Z2887,Z7161,Z2887,Z2887⟩,⟨Z3721,(R (R Z7685 u21 21) u85 85),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z3990 u72 72),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1419 32),Z5158,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,(R Z6813 u83 83),Z2224,Z2224⟩,⟨(R Z3157 u121 121),(R (R Z7428 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4258,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1581 32),Z5751,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z6954 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R (R Z7523 u82 82) u101 101),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z762 79),Z4442,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨Z1843,Z6135,Z1843,Z1843⟩,⟨Z2762,(R (R (R Z7095 u21 21) u83 83) u85 85),Z2762,Z2762⟩,⟨Z3594,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3594,Z3594⟩⟩,⟨⟨Z1184,Z4630,Z1184,Z1184⟩,⟨(R u48 Z2038 48),Z6665,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,(R Z7318 u82 82),Z2988,Z2988⟩,⟨Z3771,(R (R Z7708 u89 89) u101 101),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4034 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1457 96),Z5432,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R Z6830 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3208,Z7450,Z3208,Z3208⟩⟩,⟨⟨Z590,Z4298,Z590,Z590⟩,⟨(R u32 Z1642 32),Z5792,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3434,(R Z7551 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z905 u50 50),Z4498,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1897,(R (R (R Z6403 u21 21) u83 83) u85 85),Z1897,Z1897⟩,⟨Z2802,(R (R Z7116 u21 21) u85 85),Z2802,Z2802⟩,⟨Z3642,(R (R Z7653 u21 21) u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u32 Z1219 32),Z4674,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6735 u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3031,(R (R Z7341 u21 21) u85 85),Z3031,Z3031⟩,⟨Z3829,Z7754,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z269,Z4090,Z269,Z269⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5550 u100 100),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2308,(R Z6858 u101 101),Z2308,Z2308⟩,⟨(R Z3262 u111 111),Z7476,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z641 u9 9) u15 15),Z4348,(R (R Z641 u9 9) u15 15),(R (R Z641 u9 9) u15 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5837,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7006,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3493,(R (R Z7579 u83 83) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1002,Z4542,Z1002,Z1002⟩,⟨Z1966,(R (R Z6468 u21 21) u85 85),Z1966,Z1966⟩,⟨Z2841,(R Z7137 u101 101),Z2841,Z2841⟩,⟨Z3675,(R (R Z7669 u21 21) u85 85),Z3675,Z3675⟩⟩,⟨⟨Z1312,Z4710,Z1312,Z1312⟩,⟨(R u74 Z2166 74),Z6773,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3082,Z7364,Z3082,Z3082⟩,⟨Z3862,Z7776,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3884,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1380,Z4916,Z1380,Z1380⟩,⟨Z2202,(R Z6799 u82 82),Z2202,Z2202⟩,⟨(R Z3131 u57 57),(R Z7408 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z375,Z4162,Z375,Z375⟩,⟨(R u96 Z1557 96),(R Z5714 u100 100),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z6922,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z702 74),Z4404,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6005,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2731 u85 85) u101 101),Z7059,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3555,(R (R Z7609 u83 83) u101 101),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4594,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2009,Z6580,Z2009,Z2009⟩,⟨Z2892,Z7167,Z2892,Z2892⟩,⟨Z3735,(R (R Z7689 u89 89) u101 101),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z4002 u72 72),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u32 Z1426 32),Z5189,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2231,Z2231⟩,⟨Z3180,(R (R Z7432 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u15 15),Z4270,(R (R (R Z534 u3 3) u9 9) u15 15),(R (R (R Z534 u3 3) u9 9) u15 15)⟩,⟨(R u96 Z1603 96),(R Z5764 u100 100),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),(R Z6965 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R Z7529 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z4458,(R (R (R u79 Z773 79) u80 80) u111 111),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨Z1875,(R (R Z6301 u21 21) u85 85),Z1875,Z1875⟩,⟨Z2780,(R Z7100 u83 83),Z2780,Z2780⟩,⟨Z3615,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4638,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2045 48),Z6692,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7326 u83 83),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3794,(R Z7721 u89 89),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z249,(R Z4044 u72 72),Z249,Z249⟩,⟨Z1472,(R Z5464 u100 100),Z1472,Z1472⟩,⟨(R u48 Z2260 48),(R Z6836 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3223,Z7454,Z3223,Z3223⟩⟩,⟨⟨(R u74 Z595 74),Z4308,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1647 96),Z5801,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 (R (R Z2487 u80 80) u111 111) 112),(R (R Z6984 u89 89) u101 101),(R u112 (R (R Z2487 u80 80) u111 111) 112),(R u112 (R (R Z2487 u80 80) u111 111) 112)⟩,⟨Z3445,(R Z7563 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨Z1929,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1929,Z1929⟩,⟨Z2816,(R (R Z7120 u89 89) u101 101),Z2816,Z2816⟩,⟨Z3649,(R (R Z7657 u21 21) u85 85),Z3649,Z3649⟩⟩,⟨⟨(R u96 Z1236 96),Z4682,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6739,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7346 u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z3842,Z7759,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,⟨Z1519,Z5579,Z1519,Z1519⟩,⟨Z2315,Z6866,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7487,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u79 Z647 79),Z4362,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1723,Z5863,Z1723,Z1723⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7013 u101 101),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3500,(R (R Z7587 u83 83) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1015,(R Z4556 u100 100),Z1015,Z1015⟩,⟨Z1970,(R (R Z6480 u21 21) u85 85),Z1970,Z1970⟩,⟨Z2865,Z7142,Z2865,Z2865⟩,⟨Z3684,(R (R Z7673 u21 21) u85 85),Z3684,Z3684⟩⟩,⟨⟨(R Z1328 u10 10),Z4720,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2170,(R Z6779 u82 82),Z2170,Z2170⟩,⟨Z3092,(R Z7375 u101 101),Z3092,Z3092⟩,⟨Z3868,Z7784,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3931,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1405,Z4945,Z1405,Z1405⟩,⟨Z2206,(R Z6804 u82 82),Z2206,Z2206⟩,⟨Z3141,(R Z7416 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z497 74),Z4170,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1561 96),Z5722,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z706,Z4414,Z706,Z706⟩,⟨(R (R Z1817 u67 67) u115 115),Z6023,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2744,Z7065,Z2744,Z2744⟩,⟨Z3561,(R Z7619 u83 83),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4606,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z6608 u101 101),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z2962,(R (R Z7295 u21 21) u85 85),Z2962,Z2962⟩,⟨Z3760,(R Z7694 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R Z4014 u72 72),Z194,Z194⟩,⟨(R u96 Z1440 96),Z5372,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2238 u111 111),(R (R Z6822 u21 21) u85 85),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3189,(R (R Z7436 u89 89) u101 101),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z544 79),Z4282,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1607 96),(R Z5778 u100 100),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R Z7537 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4474 u100 100),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1885,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1885,Z1885⟩,⟨(R Z2785 u114 114),(R (R Z7108 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3619,(R (R Z7645 u21 21) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1203 32),Z4650,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R Z6718 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R (R Z7333 u21 21) u85 85),Z3005,Z3005⟩,⟨Z3813,Z7737,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z257,Z4062,Z257,Z257⟩,⟨Z1485,Z5499,Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z6841,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,Z7459,Z3236,Z3236⟩⟩,⟨⟨(R u74 Z606 74),Z4322,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1652 96),Z5811,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2520 113),(R Z6993 u101 101),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3452,(R (R (R (R Z7570 u21 21) u83 83) u85 85) u101 101),Z3452,Z3452⟩⟩,⟨⟨Z989,Z4518,Z989,Z989⟩,⟨Z1936,(R (R Z6457 u21 21) u85 85),Z1936,Z1936⟩,⟨Z2827,(R Z7127 u89 89),Z2827,Z2827⟩,⟨Z3660,(R (R (R Z7661 u21 21) u85 85) u101 101),Z3660,Z3660⟩⟩,⟨⟨(R Z1250 u72 72),Z4692,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2138,Z6744,Z2138,Z2138⟩,⟨(R (R Z3051 u115 115) u121 121),Z7355,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z3849,Z7764,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4130,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1523 32),Z5624,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,Z6871,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7492 u82 82) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z654,Z4374,Z654,Z654⟩,⟨(R Z1733 u50 50),Z5867,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R (R Z2679 u100 100) u115 115),Z7023,(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3506,(R Z7591 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4564 u100 100),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1974 u101 101),(R (R Z6488 u21 21) u85 85),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2870,(R Z7147 u101 101),Z2870,Z2870⟩,⟨Z3703,(R (R Z7677 u21 21) u85 85),Z3703,Z3703⟩⟩,⟨⟨(R u74 Z1352 74),Z4730,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2177 74),(R Z6785 u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3101,Z7386,Z3101,Z3101⟩,⟨Z3872,Z7796,Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z3978 u72 72),Z158,Z158⟩,⟨(R (R Z1412 u83 83) u89 89),Z5091,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2217,(R Z6809 u83 83),Z2217,Z2217⟩,⟨(R Z3153 u121 121),(R (R Z7424 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4182,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),Z5744,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z6949 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,(R (R Z7516 u82 82) u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z716 74),Z4426,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1822,(R Z6059 u89 89),Z1822,Z1822⟩,⟨Z2754,(R (R Z7082 u82 82) u83 83),Z2754,Z2754⟩,⟨Z3572,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z1165,Z4620,Z1165,Z1165⟩,⟨(R (R Z2029 u101 101) u111 111),Z6645,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7308 u21 21) u82 82) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3764,(R Z7699 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4026 u72 72),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1450 96),Z5410,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3193,(R Z7445 u101 101),Z3193,Z3193⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4290,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1632 32),(R Z5785 u100 100),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2460 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3428,(R (R Z7542 u82 82) u101 101),Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4486,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1892,(R (R Z6372 u82 82) u101 101),Z1892,Z1892⟩,⟨Z2791,(R (R Z7112 u21 21) u85 85),Z2791,Z2791⟩,⟨Z3635,(R (R Z7649 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨(R u32 Z1212 32),Z4662,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7337 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3823,(R Z7743 u101 101),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z263,Z4078,Z263,Z263⟩,⟨(R Z1490 u21 21),Z5508,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2292 u100 100),Z6850,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3255,Z7469,Z3255,Z3255⟩⟩,⟨⟨Z627,Z4336,Z627,Z627⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5816,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2646,Z7000,Z2646,Z2646⟩,⟨Z3458,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z993,Z4534,Z993,Z993⟩,⟨Z1948,(R (R (R Z6463 u21 21) u85 85) u101 101),Z1948,Z1948⟩,⟨(R Z2836 u115 115),Z7132,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3666,(R (R (R Z7665 u21 21) u85 85) u101 101),Z3666,Z3666⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z4698,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2159 u10 10),(R (R Z6767 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3077,Z7359,Z3077,Z3077⟩,⟨Z3856,(R Z7770 u101 101),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u15 15),Z4138,(R (R Z322 u3 3) u15 15),(R (R Z322 u3 3) u15 15)⟩,⟨(R u32 Z1533 32),Z5679,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2343 u101 101) u111 111),Z6878,(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3319,(R (R Z7499 u82 82) u83 83),Z3319,Z3319⟩⟩,⟨⟨Z664,Z4386,Z664,Z664⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z5955,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R u49 Z2687 49),Z7029,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3515,(R Z7599 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z1095,(R Z4574 u100 100),Z1095,Z1095⟩,⟨Z1978,(R Z6508 u89 89),Z1978,Z1978⟩,⟨Z2878,Z7156,Z2878,Z2878⟩,⟨Z3710,(R (R Z7681 u21 21) u85 85),Z3710,Z3710⟩⟩,⟨⟨Z1369,(R (R Z4741 u72 72) u100 100),Z1369,Z1369⟩,⟨(R u74 Z2181 74),Z6791,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3108,Z7395,Z3108,Z3108⟩,⟨Z3876,(R Z7809 u101 101),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3881,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1375,(R Z4875 u72 72),Z1375,Z1375⟩,⟨Z2193,(R Z6796 u82 82),Z2193,Z2193⟩,⟨(R Z3126 u57 57),(R (R Z7403 u82 82) u101 101),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),Z4154,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R u96 Z1548 96),Z5706,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z6899,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,(R (R (R (R Z7504 u21 21) u82 82) u85 85) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R Z694 u10 10),Z4398,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1787 u3 3),(R (R Z5983 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2708 113),(R (R Z7056 u21 21) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3540,(R (R Z7605 u83 83) u101 101),Z3540,Z3540⟩⟩,⟨⟨(R Z1119 u21 21),(R Z4584 u100 100),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1996,Z6564,Z1996,Z1996⟩,⟨Z2888,Z7163,Z2888,Z2888⟩,⟨Z3722,(R (R Z7686 u21 21) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z3994 u72 72),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1420 32),Z5163,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,(R Z6814 u83 83),Z2225,Z2225⟩,⟨Z3158,(R (R Z7429 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z512,Z4260,Z512,Z512⟩,⟨(R u96 Z1599 96),(R Z5757 u100 100),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R Z6957 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,(R Z7525 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z764 79),Z4446,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1844,Z6160,Z1844,Z1844⟩,⟨Z2774,(R Z7097 u83 83),Z2774,Z2774⟩,⟨Z3596,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3596,Z3596⟩⟩,⟨⟨Z1194,Z4633,Z1194,Z1194⟩,⟨(R u48 Z2039 48),Z6672,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2991,Z2991⟩,⟨Z3773,(R (R Z7710 u89 89) u101 101),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4036 u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1458 96),Z5441,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R Z6832 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3210,Z7451,Z3210,Z3210⟩⟩,⟨⟨(R Z591 u10 10),Z4300,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1643 96),Z5794,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,(R Z7553 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R Z906 u50 50),Z4500,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1924,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1924,Z1924⟩,⟨Z2807,(R (R Z7117 u21 21) u85 85),Z2807,Z2807⟩,⟨Z3644,(R (R Z7654 u21 21) u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u32 Z1221 32),Z4676,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6736 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3032,(R (R Z7342 u21 21) u85 85),Z3032,Z3032⟩,⟨Z3830,Z7755,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z270,Z4094,Z270,Z270⟩,⟨(R Z1516 u85 85),Z5558,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2312,(R Z6859 u101 101),Z2312,Z2312⟩,⟨Z3264,Z7482,Z3264,Z3264⟩⟩,⟨⟨(R Z643 u9 9),Z4350,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5849,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7007,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3495,(R (R (R Z7580 u83 83) u89 89) u101 101),Z3495,Z3495⟩⟩,⟨⟨Z1004,Z4546,Z1004,Z1004⟩,⟨Z1967,(R (R Z6469 u21 21) u85 85),Z1967,Z1967⟩,⟨Z2861,Z7138,Z2861,Z2861⟩,⟨Z3679,(R (R Z7670 u21 21) u85 85),Z3679,Z3679⟩⟩,⟨⟨Z1314,Z4714,Z1314,Z1314⟩,⟨Z2167,Z6774,Z2167,Z2167⟩,⟨Z3086,Z7367,Z3086,Z3086⟩,⟨Z3863,Z7780,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1383,Z4919,Z1383,Z1383⟩,⟨Z2203,(R Z6800 u82 82),Z2203,Z2203⟩,⟨Z3134,(R Z7410 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z377,Z4164,Z377,Z377⟩,⟨(R u96 Z1558 96),(R Z5715 u100 100),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z6924 u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u74 Z703 74),Z4406,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1812 u100 100) u115 115),Z6008,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2734,(R Z7060 u101 101),Z2734,Z2734⟩,⟨Z3557,(R (R Z7611 u83 83) u101 101),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4598,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2010,Z6583,Z2010,Z2010⟩,⟨Z2946,Z7168,Z2946,Z2946⟩,⟨Z3756,(R Z7691 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z4006 u72 72),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u32 Z1430 32),(R Z5330 u100 100),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,(R (R Z6819 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3181,(R (R Z7433 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z535 u9 9) u15 15),(R Z4274 u100 100),(R (R Z535 u9 9) u15 15),(R (R Z535 u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1604 79) 96),(R Z5767 u100 100),(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨Z2399,(R Z6966 u83 83),Z2399,Z2399⟩,⟨Z3393,(R (R Z7531 u82 82) u101 101),Z3393,Z3393⟩⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z4462,(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1879,(R (R Z6304 u21 21) u85 85),Z1879,Z1879⟩,⟨(R Z2781 u114 114),(R Z7103 u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3616,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3616,Z3616⟩⟩,⟨⟨(R Z1198 u85 85),Z4642,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2047 48),Z6704,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7328 u83 83),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3799,(R Z7727 u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z250,(R Z4046 u72 72),Z250,Z250⟩,⟨Z1473,Z5473,Z1473,Z1473⟩,⟨(R u48 Z2261 48),(R Z6837 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3233,Z7455,Z3233,Z3233⟩⟩,⟨⟨Z600,Z4310,Z600,Z600⟩,⟨(R u96 Z1648 96),Z5807,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6987 u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3446,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4512,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1930,(R (R Z6453 u21 21) u85 85),Z1930,Z1930⟩,⟨Z2821,(R Z7122 u89 89),Z2821,Z2821⟩,⟨Z3651,(R (R Z7658 u21 21) u85 85),Z3651,Z3651⟩⟩,⟨⟨(R u96 Z1238 96),Z4686,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6740 u101 101),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7351 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z3843,Z7760,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4110,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u32 Z1520 32),Z5583,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,Z6868,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u79 Z648 79),Z4364,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1725,Z5864,Z1725,Z1725⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7014 u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3501,(R Z7588 u83 83),Z3501,Z3501⟩⟩,⟨⟨Z1034,(R Z4558 u100 100),Z1034,Z1034⟩,⟨(R Z1971 u101 101),(R (R Z6481 u21 21) u85 85),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2866,Z7143,Z2866,Z2866⟩,⟨Z3697,(R (R Z7674 u21 21) u85 85),Z3697,Z3697⟩⟩,⟨⟨(R Z1330 u10 10),Z4721,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2171 74),(R (R Z6781 u21 21) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3093,Z7381,Z3093,Z3093⟩,⟨Z3869,Z7785,Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5001,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2209,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2209,Z2209⟩,⟨Z3147,(R Z7419 u83 83),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z498 74),Z4172,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1570,Z5724,Z1570,Z1570⟩,⟨(R u48 Z2363 48),Z6940,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R (R Z7512 u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z707,Z4416,Z707,Z707⟩,⟨Z1819,(R (R Z6053 u21 21) u85 85),Z1819,Z1819⟩,⟨Z2748,Z7066,Z2748,Z2748⟩,⟨Z3563,(R Z7621 u83 83),Z3563,Z3563⟩⟩,⟨⟨(R Z1147 u82 82),Z4610,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6616 u101 101),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z2965,Z7297,Z2965,Z2965⟩,⟨Z3761,(R Z7695 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4018 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1444 96),(R Z5374 u100 100),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u111 111),(R (R Z6823 u21 21) u85 85),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3190,(R Z7437 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z545 79),Z4284,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R u79 Z1608 79) 96),(R Z5780 u100 100),(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u48 Z2406 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R Z7538 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4478,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1886,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1886,Z1886⟩,⟨(R Z2786 u114 114),(R (R Z7109 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3620,(R (R Z7646 u21 21) u85 85),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1206 32),Z4654,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,(R (R Z7334 u21 21) u85 85),Z3006,Z3006⟩,⟨Z3817,Z7738,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z258,Z4066,Z258,Z258⟩,⟨(R Z1487 u21 21),Z5501,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2280 112),Z6842,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3248,Z7460,Z3248,Z3248⟩⟩,⟨⟨(R u74 Z607 74),Z4326,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1654 96),Z5813,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z6996,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3454,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z990,Z4522,Z990,Z990⟩,⟨Z1937,(R (R Z6459 u21 21) u85 85),Z1937,Z1937⟩,⟨Z2833,Z7128,Z2833,Z2833⟩,⟨Z3661,(R (R (R Z7662 u21 21) u85 85) u101 101),Z3661,Z3661⟩⟩,⟨⟨Z1255,Z4693,Z1255,Z1255⟩,⟨Z2139,Z6746,Z2139,Z2139⟩,⟨Z3052,Z7356,Z3052,Z3052⟩,⟨Z3852,Z7766,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z300,Z4132,Z300,Z300⟩,⟨(R u32 Z1530 32),Z5649,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2331,Z6872,Z2331,Z2331⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7494 u82 82) u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u79 Z658 79),Z4378,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1735 u50 50),Z5870,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2681,Z7025,Z2681,Z2681⟩,⟨Z3509,(R Z7595 u83 83),Z3509,Z3509⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4566 u100 100),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1975 u101 101),(R (R Z6489 u21 21) u85 85),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2872,(R Z7148 u101 101),Z2872,Z2872⟩,⟨Z3704,(R (R Z7678 u21 21) u85 85),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z4733 u72 72),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u74 Z2178 74),Z6786,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3103,Z7388,Z3103,Z3103⟩,⟨Z3873,(R Z7798 u101 101),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z3980 u72 72),Z159,Z159⟩,⟨Z1413,Z5100,Z1413,Z1413⟩,⟨Z2218,(R (R Z6810 u83 83) u101 101),Z2218,Z2218⟩,⟨(R Z3154 u121 121),(R (R Z7425 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4184,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1576 32),Z5748,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R Z6950 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R (R Z7520 u82 82) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z717,(R Z4430 u100 100),Z717,Z717⟩,⟨Z1828,Z6092,Z1828,Z1828⟩,⟨(R Z2755 u50 50),(R (R (R Z7083 u21 21) u82 82) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3578,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3578,Z3578⟩⟩,⟨⟨Z1167,Z4624,Z1167,Z1167⟩,⟨Z2030,Z6648,Z2030,Z2030⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7309 u82 82) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3765,(R Z7701 u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4028 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1451 96),Z5411,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3201,Z7446,Z3201,Z3201⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨(R u32 Z1633 32),(R Z5786 u100 100),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3430,(R (R Z7545 u82 82) u101 101),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1893,(R Z6377 u82 82),Z1893,Z1893⟩,⟨Z2795,(R (R Z7113 u21 21) u85 85),Z2795,Z2795⟩,⟨Z3637,(R (R Z7650 u21 21) u85 85),Z3637,Z3637⟩⟩,⟨⟨(R u32 Z1215 32),Z4664,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,Z6726,Z2084,Z2084⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7338 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3826,(R Z7747 u101 101),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z264,Z4080,Z264,Z264⟩,⟨Z1502,Z5531,Z1502,Z1502⟩,⟨Z2295,Z6851,Z2295,Z2295⟩,⟨(R Z3258 u111 111),Z7470,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z628,Z4338,Z628,Z628⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5828,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z7001 u101 101),Z2647,Z2647⟩,⟨Z3488,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3488,Z3488⟩⟩,⟨⟨Z996,Z4536,Z996,Z996⟩,⟨Z1950,(R (R (R Z6464 u21 21) u85 85) u101 101),Z1950,Z1950⟩,⟨(R Z2838 u115 115),Z7133,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3668,(R (R (R Z7666 u21 21) u85 85) u101 101),Z3668,Z3668⟩⟩,⟨⟨Z1307,Z4702,Z1307,Z1307⟩,⟨(R Z2162 u10 10),(R Z6768 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3078,Z7360,Z3078,Z3078⟩,⟨Z3859,(R Z7773 u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u15 15),Z4142,(R (R Z326 u3 3) u15 15),(R (R Z326 u3 3) u15 15)⟩,⟨(R u32 Z1534 32),Z5686,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u111 111),(R (R Z6889 u21 21) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3320,(R (R Z7500 u82 82) u83 83),Z3320,Z3320⟩⟩,⟨⟨(R Z669 u73 73),Z4390,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z5973 u82 82),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u49 Z2692 49),Z7030,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3530,(R Z7601 u83 83),Z3530,Z3530⟩⟩,⟨⟨Z1107,(R Z4576 u100 100),Z1107,Z1107⟩,⟨Z1988,(R Z6517 u89 89),Z1988,Z1988⟩,⟨Z2879,Z7158,Z2879,Z2879⟩,⟨Z3716,(R (R Z7682 u21 21) u85 85),Z3716,Z3716⟩⟩,⟨⟨Z1371,(R Z4744 u72 72),Z1371,Z1371⟩,⟨(R u74 Z2182 74),Z6792,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3109,Z7397,Z3109,Z3109⟩,⟨Z3877,Z7827,Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41628 ok41628)
