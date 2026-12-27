import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s33234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 9076743930354720194596) (lf 57349)) (node (lf 11879653541) (lf 7895963151853741735960) (lf 11879653541) (lf 11879653541)) (node (lf 14564270217) (lf 8855355985369596788782) (lf 14564270217) (lf 14564270217)) (node (lf 2105553) (lf 1157554860163170378) (lf 2105553) (lf 2105553))) (node (node (lf 112160656195722) (lf 3342667) (lf 9002920943954426413126) (lf 112160656195722)) (node (lf 16241868980) (lf 6641539521041959993372) (lf 16241868980) (lf 16241868980)) (node (lf 5436448785) (lf 9372062992111659581512) (lf 5436448785) (lf 5436448785)) (node (lf 139104127590573) (lf 7453367386077380771848) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124059) (lf 6862963501421172195358) (lf 4094124059) (lf 4094124059)) (node (lf 135804116066455) (lf 88519813742600) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 8707754993589701623822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014032031895) (lf 1144052856904466556) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564861) (lf 8043600163634562908200) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 1107974029354909722) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345000124) (lf 7231862351899992031258) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 7748524314949199642662) (lf 2617434119)) (node (lf 7315365933) (lf 9150368770466037219352) (lf 7315365933) (lf 7315365933)) (node (lf 8634058123378647646346) (lf 8043618184630142189620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676901) (lf 1126029660020228204) (lf 15906676901) (lf 15906676901))) (node (node (lf 113811198713999) (lf 3359063) (lf 8707809069770579001418) (lf 113811198713999)) (node (lf 12416622757) (lf 7600815248872875294748) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 9372062994310682837068) (lf 185823237144659) (lf 185823237144659)) (node (lf 7449731119) (lf 1062924286232985608) (lf 7449731119) (lf 7449731119))) (node (node (lf 50031738724379) (lf 918841536836894748) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 8043600158137004769310) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 1157532865903755278) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371592886) (lf 1098956382189502478) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270353) (lf 6715398548333900709904) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 9150512894450206359592) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 1125990077601628196) (lf 14832803997) (lf 14832803997)) (node (lf 1153061708849987774) (lf 7305793443383040573466) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 110511187435657) (lf 3440941) (lf 9224317884044176670758) (lf 110511187435657)) (node (lf 855780697969049742) (lf 9371765728147973521432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432133) (lf 9371900852629469298742) (lf 14027432133) (lf 14027432133)) (node (lf 16174882985) (lf 7748272096877392019464) (lf 16174882985) (lf 16174882985))) (node (node (lf 11879456905) (lf 3375473) (lf 9076897092324469669996) (lf 11879456905)) (node (lf 135802102669479) (lf 7600896313666168111132) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230532) (lf 9298239994716249522262) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846348531) (lf 6051225688587089690638) (lf 16846348531) (lf 16846348531))) (node (node (lf 981871590655615114) (lf 918841537642201128) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091037) (lf 8043681222930297585694) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905995) (lf 909815645481811990) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731871803) (lf 7453232285785140805654) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125355869667493) (lf 5829873772398985314328) (lf 125355869667493) (lf 125355869667493)) (node (lf 1026932878649893058) (lf 9150485875051465343020) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967070927) (lf 1107976778603741222) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 1098962979259269146) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1269899) (lf 3547567) (lf 8707773037675025088580) (lf 1269899)) (node (lf 11879702701) (lf 7896134288639582126104) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 8043735281518988918842) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 6125057697579801018376) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 8855419025868775440412) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 725162012505718792) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028069) (lf 7305658328797149446158) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1810589) (lf 963882483530252364) (lf 1810589) (lf 1810589)) (node (lf 12819292335) (lf 9298239963929923944478) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139035) (lf 882794047985975322) (lf 138003542139035) (lf 138003542139035)) (node (lf 9372081034554964132026) (lf 9076689879462610255894) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1384489) (lf 7822131139562495524888) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 1056857) (lf 909835981346619425) (lf 1056857) (lf 1056857)) (node (lf 3293455) (lf 7748515306650433257508) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597579) (lf 3293467) (lf 1107975676206366756) (lf 1597579)) (node (lf 11879653513) (lf 9297915701458217795608) (lf 11879653513) (lf 11879653513)) (node (lf 1486237360290627659) (lf 8855364992568851546158) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1990885) (lf 1107996569813041226) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3539277) (lf 945864780781600838) (lf 1171471)) (node (lf 1387141674337476644) (lf 7526983236581629083676) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027448525) (lf 9371873843126332932172) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007368016167084) (lf 7453376393276635529224) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893321) (lf 1135014318145765392) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 6715398556030482104350) (lf 8254873627) (lf 8254873627)) (node (lf 9076770979996205891734) (lf 1157559253780561928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 9224263827654508593166) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014031999119) (lf 6346382602065745772560) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105535) (lf 7600896320263237877800) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 882795697723179044) (lf 6241820749) (lf 6241820749)) (node (lf 69827243729007) (lf 738675008666370074) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 13745036271623) (lf 3309863) (lf 9076689888258703278118) (lf 13745036271623)) (node (lf 12684992677) (lf 7379508360984463310872) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162635) (lf 9371864822732938641460) (lf 59928820162635) (lf 59928820162635)) (node (lf 974959) (lf 137449758998638) (lf 974959) (lf 974959))) (node (node (lf 927828394321764490) (lf 3375457) (lf 9076861044835752968266) (lf 927828394321764490)) (node (lf 1499191) (lf 8043555121041219354652) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 9371927887421373104206) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 62129856946257) (lf 1125974681821495304) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10404224882845128286218) (lf 981891931620196380) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094009373) (lf 7600896314765679738910) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 1157554856136638478) (lf 16711885015) (lf 16711885015)) (node (lf 66528305946681) (lf 9224480000436622770190) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319057) (lf 8043618164838932889616) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 9372026945722454507560) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 891803996489564198) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 9076680874462378754074) (lf 1056889) (lf 1056889)))) (node (node (node (lf 109961364504713) (lf 3522863) (lf 1107976775717994534) (lf 109961364504713)) (node (lf 855780697969049742) (lf 8043618169236979400728) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898132676) (lf 9372062982216054931510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131956697792680) (lf 6051207670890045292552) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 12147990681) (lf 3482023) (lf 1126035154961088622) (lf 12147990681)) (node (lf 12282290327) (lf 8855274910680699322396) (lf 12282290327) (lf 12282290327)) (node (lf 14832804051) (lf 9372026973210245202010) (lf 14832804051) (lf 14832804051)) (node (lf 2056435) (lf 693632415322816526) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 927848737299611694) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 9298077834343338311710) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 1062938032812687382) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140467) (lf 9076545764274534137878) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 30239724216359) (lf 7379400274593406222360) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839069255) (lf 9150503889449974857772) (lf 5839069255) (lf 5839069255)) (node (lf 17114587351) (lf 1157533969039278148) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 9224480007033692536858) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624369291) (lf 3260741) (lf 945863681269973060) (lf 13624369291)) (node (lf 11879686313) (lf 9371873814539030609944) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728646) (lf 8855419042361449857082) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1639378441399271468) (lf 738665113061720072) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10256777031044749778950) (lf 3244411) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120639513) (lf 9372026939125384740892) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 747686057956655112) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 747675610851360782) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52228882915351) (lf 981897981551394894) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 7600842277067709333544) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 909815645750247450) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732084845) (lf 909809595483504662) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10920688686960707141640) (lf 9150296712871999160344) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12101460473106039095304) (lf 8043618181331607306286) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827037) (lf 1157554859894734918) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 9224254832549881741348) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 4630814725) (lf 3440925) (lf 7453367402570055188518) (lf 4630814725)) (node (lf 163831125229612) (lf 6715398552731947221016) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410416455883) (lf 9298140893534214635566) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990851) (lf 1157554860700041298) (lf 1990851) (lf 1990851))) (node (node (lf 43433863553039) (lf 3195219) (lf 9003074066341757288518) (lf 43433863553039)) (node (lf 1515701) (lf 8043492070646436053020) (lf 1515701) (lf 1515701)) (node (lf 14027432137) (lf 9298122895628379537484) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007367613317292) (lf 9002902895471056437256) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14563877001) (lf 878301993096364056) (lf 14563877001) (lf 14563877001)) (node (lf 12819325083) (lf 8043564129339985739806) (lf 12819325083) (lf 12819325083)) (node (lf 5973401685) (lf 1157507577135939598) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672215) (lf 9002920913168100835342) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191075032088930599054) (lf 6862900443329807499280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 7527172394363048755240) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 909817293339967524) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 7305658335394219212826) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 22541666164741) (lf 3506473) (lf 909818391576526886) (lf 22541666164741)) (node (lf 1433647) (lf 7379517368183718068248) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504260) (lf 8043618185729653817398) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 974887) (lf 1126035157578367094) (lf 974887) (lf 974887))) (node (node (lf 26939175854089) (lf 3490145) (lf 9224480033421971603530) (lf 26939175854089)) (node (lf 65424633159703) (lf 8043564128240474112028) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 9372062995410194464846) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 6124994650483552600078) (lf 16175177937) (lf 16175177937))) (node (node (lf 87421711769739) (lf 900827138461597726) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107373) (lf 8855274911780210950174) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 141296774529038) (lf 14564368537) (lf 14564368537)) (node (lf 13872528070710125068344) (lf 693636813369327638) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1315075283132653572) (lf 9371864802941729341456) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459212463588810756) (lf 8855220876281263800364) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376087583) (lf 945847192018108454) (lf 6376087583) (lf 6376087583)) (node (lf 2105593) (lf 9076689881661633511450) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1138699) (lf 3359035) (lf 9224480013630762303526) (lf 1138699)) (node (lf 3288719377) (lf 8043681219631762702360) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 8043681238323460374586) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 8707538817509052563464) (lf 16846266603) (lf 16846266603))) (node (node (lf 12080873624) (lf 3228021) (lf 12080873624) (lf 12080873624)) (node (lf 135801968320663) (lf 7896107269240841109532) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368581) (lf 9372081028500401651824) (lf 14564368581) (lf 14564368581)) (node (lf 68727597867061) (lf 7305649321597894688782) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958042) (lf 927848737836482614) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341879) (lf 9298086841542593069086) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 1157559254720086038) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067163835) (lf 8707745990788493377558) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 3154436103) (lf 6346391613663047041048) (lf 3154436103) (lf 3154436103)) (node (lf 5839052807) (lf 9298086849239174463532) (lf 5839052807) (lf 5839052807)) (node (lf 17114587295) (lf 1157540566109143108) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 7748380198661611896868) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11611119755) (lf 3408201) (lf 9076861041537218084932) (lf 11611119755)) (node (lf 16174686377) (lf 9371909843336049639448) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378695822) (lf 9298239979323086733370) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127639757) (lf 7231871349203642138632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782161559) (lf 3375485) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 6641584558137745408030) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 891787497707937800) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618513076) (lf 7305793436785970806798) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696838159) (lf 1135023667417153620) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 7600869298665473605672) (lf 516145) (lf 516145)) (node (lf 138003407855771) (lf 1062938033081122842) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 9076743922658138800150) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 92919941079177) (lf 6420223625954293252120) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 7600959373956556062766) (lf 110514274869385) (lf 110514274869385)) (node (lf 1826977) (lf 141300532625478) (lf 1826977) (lf 1826977)) (node (lf 3211543) (lf 891802893555384356) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 4764803079) (lf 3490079) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 1417261) (lf 7600842268271616311320) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 9372062977818008420398) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876165) (lf 1126015366369067090) (lf 1876165) (lf 1876165))) (node (node (lf 81605370651179753903570950) (lf 3342675) (lf 1107994367904038982) (lf 81605370651179753903570950)) (node (lf 16443220149) (lf 9371657643955939688476) (lf 16443220149) (lf 16443220149)) (node (lf 8855378520966094717072) (lf 9150666036628746534988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826572574767) (lf 909801898902110216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 878297595318222876) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 6862999530218191224862) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 1157515273717448718) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 9076743918260092289038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1318945) (lf 6715371526736136437776) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 8043681228427855724584) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 90170758905892) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118619870) (lf 747682207921127450) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 40134926082057) (lf 3260715) (lf 8707809049979369701414) (lf 40134926082057)) (node (lf 7449468943) (lf 7896026202248525037592) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 9150485880549023481910) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711983273) (lf 6124958618387998687240) (lf 16711983273) (lf 16711983273))) (node (node (lf 10035389090458612408328) (lf 3244397) (lf 1126015363751723090) (lf 10035389090458612408328)) (node (lf 12416639143) (lf 8043600157037493141532) (lf 12416639143) (lf 12416639143)) (node (lf 64327403610181) (lf 9372026969911710318676) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 8707538820807587446798) (lf 16577896691) (lf 16577896691))) (node (node (lf 120409073885339) (lf 981891931754414110) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 7527172388865490616350) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 725164212468531222) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 8707601875600417259542) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125905692598437) (lf 9371927853336512643088) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 7379535393577343860780) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 91270270533670) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 945840591525789722) (lf 3195139) (lf 3195139)))) (node (node (node (lf 221195) (lf 3440961) (lf 891820485741428804) (lf 221195)) (node (lf 7583703085) (lf 9371846792941266337816) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 9371864826031473524794) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 6125012661583527231496) (lf 1941613) (lf 1941613))) (node (node (lf 14228553884) (lf 3408249) (lf 14228553884) (lf 14228553884)) (node (lf 3825655849) (lf 9371864809538799108124) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 141303082745889) (lf 1761367) (lf 1761367)) (node (lf 1675405039931916340) (lf 738668411596603406) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12684861595) (lf 1135014320964337722) (lf 12684861595) (lf 12684861595)) (node (lf 12819325111) (lf 8855419026968287068190) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 747682203089248282) (lf 121510733439179) (lf 121510733439179)) (node (lf 138004481663163) (lf 7748524306153106620438) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100067236446375) (lf 6862900447727854010392) (lf 100067236446375) (lf 100067236446375)) (node (lf 113263121064130) (lf 9371927868729675431980) (lf 113263121064130) (lf 113263121064130)) (node (lf 761945) (lf 1157559257807093828) (lf 761945) (lf 761945)) (node (lf 3211529) (lf 9076545771971115532324) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13758603409) (lf 3195211) (lf 9224480030123436720196) (lf 13758603409)) (node (lf 16308986037) (lf 9372080980121890029592) (lf 16308986037) (lf 16308986037)) (node (lf 7583965263) (lf 9298086864632337252424) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091597) (lf 747672312316477448) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117659959230615) (lf 3473789) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416524441) (lf 7527028273677414498334) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 945844441561317384) (lf 122609976631447) (lf 122609976631447)) (node (lf 9298276040562678857908) (lf 882783599672721422) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550798358) (lf 1080983770423492698) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 7379517376979811090472) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 84671053283354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1107967979624972310) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335497) (lf 7379454317788934766616) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512009) (lf 9150485876150976970798) (lf 13490512009) (lf 13490512009)) (node (lf 1810593) (lf 1126008766681628705) (lf 1810593) (lf 1810593)) (node (lf 3408153) (lf 909817292064899108) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3195163) (lf 9224317882944665042980) (lf 90117)) (node (lf 101716168319113) (lf 8043537104443686584344) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 9298077843139431333934) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 111061479833674) (lf 1712289) (lf 1712289))) (node (node (lf 112161729937546) (lf 3391821) (lf 9076707920249398837318) (lf 112161729937546)) (node (lf 16241868982) (lf 6715326497336932417564) (lf 16241868982) (lf 16241868982)) (node (lf 7583965257) (lf 9372081006510169096264) (lf 7583965257) (lf 7583965257)) (node (lf 130307497500845) (lf 8707745983091911983112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028833030774806) (lf 3506559) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 67624059232283) (lf 7379472335485979164702) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 74775448633352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440148023) (lf 891790798927478798) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122606218076311) (lf 6715299469142098378768) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564857) (lf 9150404808059149271080) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 1157560354500165658) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513899808129212) (lf 7305649328194964455450) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 8707755006783841157158) (lf 4764917767)) (node (lf 11068532865974057410596) (lf 9297942723055982067736) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8634058124478159274122) (lf 7822320306140008218676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547845) (lf 1157562559026380908) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697611) (lf 3359067) (lf 945866979804856394) (lf 113811198697611)) (node (lf 16443187381) (lf 8043537106642709839900) (lf 16443187381) (lf 16443187381)) (node (lf 185823505580115) (lf 9372081008709192351820) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826438094895) (lf 9076861008551869251592) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 32437673615371) (lf 927848736091652124) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 891801246435426318) (lf 8120901657) (lf 8120901657)) (node (lf 1144050111280234678) (lf 1107963581578461198) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319071) (lf 7600842263873569800208) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 7896161319033439420456) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 1157562554194542628) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 7453367395972985421850) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261177481) (lf 3457325) (lf 1062940778907402278) (lf 110512261177481)) (node (lf 104465417232550) (lf 7379535382582227583000) (lf 104465417232550) (lf 104465417232550)) (node (lf 15906513101) (lf 9371909859828724056118) (lf 15906513101) (lf 15906513101)) (node (lf 16711753897) (lf 8707502788712033533960) (lf 16711753897) (lf 16711753897))) (node (node (lf 14026940553) (lf 3408241) (lf 9224480052113669275756) (lf 14026940553)) (node (lf 12819292327) (lf 7822257242551085383708) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530437) (lf 9372026971011221946454) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 6125012664882062114830) (lf 16577880275) (lf 16577880275))) (node (node (lf 981886983952629915) (lf 927848736896958504) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 9150485867354883948574) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 1157536164975558678) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243499579) (lf 7748380190965030502422) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125356406538405) (lf 6198808653873847435288) (lf 125356406538405) (lf 125356406538405)) (node (lf 1026937276696404162) (lf 7600977387255553949740) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587355) (lf 1157560355305472038) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 1107970178648227866) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1663115) (lf 3178821) (lf 909834884250943556) (lf 1663115)) (node (lf 11879702697) (lf 8043708241229526974488) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 8043744288718243676218) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441600868428) (lf 7305649318299359805448) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 9150566931048665137180) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 1157507576733286408) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028053) (lf 7453232281387094294542) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 1135019269370642508) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9372026940224896368670) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 1157532866709061658) (lf 122610245066955) (lf 122610245066955)) (node (lf 9298289549712696230074) (lf 9224263832052555104278) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31338833174565) (lf 7895918115857467949080) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 8043591159733843034158) (lf 40136939708425) (lf 40136939708425)) (node (lf 729121) (lf 909835987185123398) (lf 729121) (lf 729121)) (node (lf 3375377) (lf 882795694300626980) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1589386) (lf 3326235) (lf 1125990074984284196) (lf 1589386)) (node (lf 6789194545579406164104) (lf 9371702677753190219800) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486230763086635018) (lf 9298086850338686091310) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1876163) (lf 1157560357721391178) (lf 1876163) (lf 1876163))) (node (node (lf 17043571204103) (lf 3359055) (lf 9076743949046417866822) (lf 17043571204103)) (node (lf 1387172460931514421) (lf 7600770212876601507868) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027448521) (lf 9371900864724097204300) (lf 14027448521) (lf 14027448521)) (node (lf 8855504637150434525356) (lf 7748524298456525225992) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14563877015) (lf 878288798956634136) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751533025091610) (lf 6862972508620426952734) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 1107974028146950152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672243) (lf 7748542316153569624078) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122608365592727) (lf 6862891436130552741904) (lf 122608365592727) (lf 122608365592727)) (node (lf 1548473) (lf 7822257249148155150376) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 1157532867380150308) (lf 8389369941) (lf 8389369941)) (node (lf 69827243663455) (lf 9076536759274302636058) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13745036271621) (lf 3375401) (lf 9224263840848648126502) (lf 13745036271621)) (node (lf 15906218149) (lf 7600869289869380583448) (lf 15906218149) (lf 15906218149)) (node (lf 51132458688581) (lf 9372026952319524274228) (lf 51132458688581) (lf 51132458688581)) (node (lf 909383) (lf 141304022384750) (lf 909383) (lf 909383))) (node (node (lf 927837190414786698) (lf 3408225) (lf 1107996566927294538) (lf 927837190414786698)) (node (lf 31339772698647) (lf 9297933718055750565916) (lf 31339772698647) (lf 31339772698647)) (node (lf 1089988771796639938) (lf 9150666037728258162766) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 111225898279995991998988336) (lf 9076897037348888281096) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10404368998033204142090) (lf 1080971123422527516) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107757) (lf 7822257243650597011486) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 78072707817486) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710259515480) (lf 6125012669280108625942) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1351717) (lf 9297996761853464100880) (lf 1351717) (lf 1351717)) (node (lf 1459212463857270853) (lf 9372062974519473537064) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 1157533967026012198) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 9224254827052323602458) (lf 1056881) (lf 1056881)))) (node (node (node (lf 109962438246537) (lf 3391797) (lf 1125991174495911974) (lf 109962438246537)) (node (lf 104465350049934) (lf 7600959361861928157208) (lf 104465350049934) (lf 104465350049934)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 136354744303784) (lf 6124994647185017716744) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 14295474329) (lf 3506545) (lf 9224480056511715786868) (lf 14295474329)) (node (lf 16577388711) (lf 9150422815860589019164) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 9372081016405773746266) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990867) (lf 9076491716680959082510) (lf 1990867) (lf 1990867))) (node (node (lf 51131384569883) (lf 981891932828155950) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 9371864810638310735902) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 1157554856673509398) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204713140459) (lf 9224119716864478986262) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 25841275035655) (lf 7600761203478323494936) (lf 25841275035655) (lf 25841275035655)) (node (lf 4899528711) (lf 9298077842039919706156) (lf 4899528711) (lf 4899528711)) (node (lf 14967038111) (lf 909834887673495620) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 7231871364596804927524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10537279627) (lf 3293509) (lf 9076743947946906239044) (lf 10537279627)) (node (lf 11879686289) (lf 7896161310237346398232) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 9150566947541339553850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 9002749773083725561864) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777044239291965446) (lf 3277179) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 9372080982320913285148) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 1157516372826439688) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 9002758783581515202574) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 34636696870927) (lf 1117005970372755534) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 9150368779262130241576) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356763) (lf 1157536165243994138) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732084797) (lf 9076707893861119770646) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10920724719606218145800) (lf 9297870665461944008728) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614661) (lf 9297996778346138517550) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 108859033698337) (lf 1827033) (lf 1827033)) (node (lf 3490065) (lf 7453376408669798318116) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1006706695) (lf 3473693) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 163830319906826) (lf 6862972505321892069400) (lf 163830319906826) (lf 163830319906826)) (node (lf 129206509478091) (lf 9371927869829187059758) (lf 129206509478091) (lf 129206509478091)) (node (lf 133056612303042) (lf 115459526344786) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 25840603750407) (lf 3227987) (lf 9076861042636729712710) (lf 25840603750407)) (node (lf 16443187381) (lf 8855148809891132719132) (lf 16443187381) (lf 16443187381)) (node (lf 16174948557) (lf 8855419052257054507084) (lf 16174948557) (lf 16174948557)) (node (lf 8523751535) (lf 9076689871766028861448) (lf 8523751535) (lf 8523751535))) (node (node (lf 7969822190145161576584) (lf 927848735823216664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845889723) (lf 8855220868584682405918) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 725164211931660302) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672183) (lf 9076707889463073259534) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140627843104918) (lf 8043492064049366286352) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 7600959370658021179432) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1157536165915082788) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186097745982) (lf 7453232287984164061210) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 22541666230281) (lf 3162411) (lf 9002920926362240368678) (lf 22541666230281)) (node (lf 3154436111) (lf 7527091320773662916632) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 7822320307239519846454) (lf 114912724082885) (lf 114912724082885)) (node (lf 581671) (lf 1157562559697469558) (lf 581671) (lf 581671))) (node (node (lf 44531361898505) (lf 3514795) (lf 1062964968163213394) (lf 44531361898505)) (node (lf 11437260579666835849238) (lf 8043591149838238384156) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 48933972369477) (lf 9372081009808703979598) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177905) (lf 7231799294908138962958) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008792731) (lf 918841536971112478) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 9150422816960100646942) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1157559254183215118) (lf 16711885001) (lf 16711885001)) (node (lf 16712130805) (lf 6125057705276382412822) (lf 16712130805) (lf 16712130805))) (node (node (lf 1315079681179164676) (lf 8043708236831480463376) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1459212463857246212) (lf 9297942734051098345516) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054863) (lf 1157540564095877158) (lf 6376054863) (lf 6376054863)) (node (lf 2105585) (lf 9224263834251578359834) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1812062219) (lf 3350935) (lf 7453376426261984362564) (lf 1812062219)) (node (lf 7583703087) (lf 8855337958876459368472) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330891) (lf 9150485882748046737466) (lf 61029271330891) (lf 61029271330891)) (node (lf 15906726091) (lf 675614718278418440) (lf 15906726091) (lf 15906726091))) (node (node (lf 14228357272) (lf 3309941) (lf 14228357272) (lf 14228357272)) (node (lf 9076653869361651826838) (lf 8043681221830785957916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804037) (lf 9372081032898448162936) (lf 14832804037) (lf 14832804037)) (node (lf 66528305913909) (lf 7453223274187839537166) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958042) (lf 1135014320695902262) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228243487) (lf 9371873817837565493278) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961290) (lf 1157560354231730198) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067032763) (lf 882787997719232534) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10846928735012546469894) (lf 6420178589958019465240) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12027664488512367419398) (lf 9371873825534146887724) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778333) (lf 1157554859760517188) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 8707610890496253411364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13758603403) (lf 3457353) (lf 1107993268392411204) (lf 13758603403)) (node (lf 16174686353) (lf 9298140881439586730008) (lf 16174686353) (lf 16174686353)) (node (lf 999912930287337614) (lf 9372026955618059157562) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127639725) (lf 7305658325498614562824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 3391869) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 6715371534432717832222) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 891787501667663880) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618382004) (lf 7453367389375915655182) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 52228882882575) (lf 981902379597906006) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 7822230227550390878248) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 1157554856941944858) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 1062931982814380054) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11342766245) (lf 6641584554839210524696) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 7822320302841473335342) (lf 14027399367) (lf 14027399367)) (node (lf 1810649) (lf 1157559257941311558) (lf 1810649) (lf 1810649)) (node (lf 3227927) (lf 9002902910864219226148) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1543626759) (lf 3522847) (lf 9076680881059448520742) (lf 1543626759)) (node (lf 3288703013) (lf 7822203197156533583896) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478226456770) (lf 9372080992216517935150) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1876133) (lf 141303082762348) (lf 1876133) (lf 1876133))) (node (node (lf 81605370723237347941498886) (lf 3391829) (lf 1126008766681956422) (lf 81605370723237347941498886)) (node (lf 1482917) (lf 6420223628153316507676) (lf 1482917) (lf 1482917)) (node (lf 1728595) (lf 9298239989218691383372) (lf 1728595) (lf 1728595)) (node (lf 62129856700463) (lf 9076707886164538376200) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50029859676187) (lf 878301993364799516) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 7379508364282998194206) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 747686058359308302) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822294) (lf 1062927584767868942) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270367) (lf 6862963493724590800912) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 9150485872852442087464) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 141298250924068) (lf 14832853149) (lf 14832853149)) (node (lf 1153061709118619838) (lf 9002758790178584969242) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 945847188595556390) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 8043600154838469885976) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980293) (lf 9371846809433940754486) (lf 13758980293) (lf 13758980293)) (node (lf 15369576617) (lf 7231763262812585050120) (lf 15369576617) (lf 15369576617))) (node (node (lf 9731956873) (lf 3285391) (lf 9224480037820018114642) (lf 9731956873)) (node (lf 12416639127) (lf 9371765730346996776988) (lf 12416639127) (lf 12416639127)) (node (lf 64327672045637) (lf 9372081013107238862932) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 675618016813301774) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815008776331) (lf 1080971123556745246) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091061) (lf 7600959365160463040542) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278171) (lf 1157509776696098838) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 738672809643114518) (lf 2056315) (lf 2056315))) (node (node (lf 125906229469349) (lf 9372026932528314974224) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 8043618180232095678508) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 91268123050022) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 9076743924857162055706) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033385995) (lf 3473729) (lf 9002902928456405270596) (lf 5033385995)) (node (lf 3288670225) (lf 7600977376260437671960) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 8043708259921224646714) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727060930637) (lf 7748326140072920563720) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 8043708243428550230044) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 134151224172660) (lf 48934106587159) (lf 48934106587159)) (node (lf 1675407238955171892) (lf 9002749776382260445198) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14832345243) (lf 963880284506996808) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 9150566932148176764958) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 747686059164614682) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034555501134042) (lf 8707754997987748134934) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 11678318759) (lf 7379409281792660979736) (lf 11678318759) (lf 11678318759)) (node (lf 117661167575234) (lf 9298239971626505338924) (lf 117661167575234) (lf 117661167575234)) (node (lf 761937) (lf 1157560357318737988) (lf 761937) (lf 761937)) (node (lf 3326217) (lf 9224119724561060380708) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13758734481) (lf 3244363) (lf 7748542346939895201862) (lf 13758734481)) (node (lf 12483739828) (lf 6198817663272125448220) (lf 12483739828) (lf 12483739828)) (node (lf 5436465169) (lf 9150539933640156676168) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091565) (lf 9002758780282980319240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419859607) (lf 3506557) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622825) (lf 7822176178857304195102) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 1157540562082611208) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 9076680867865308987406) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798350) (lf 1144034165206794330) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 7600878305864728363048) (lf 1056825) (lf 1056825)) (node (lf 9224362949183415074970) (lf 141297579835418) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792886373586534460) (lf 9076897045045469675542) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416524455) (lf 7527028270378879615000) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 9298059828740921819182) (lf 14027399365) (lf 14027399365)) (node (lf 1777873) (lf 1157562556476244038) (lf 1777873) (lf 1777873)) (node (lf 3424537) (lf 9076707901557701165092) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3244315) (lf 1062939679395774500) (lf 90119)) (node (lf 12416524453) (lf 8855193843688383250456) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 9371864819434403758126) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 141300801060938) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112161730035850) (lf 3457357) (lf 9224281872839343685702) (lf 112161730035850)) (node (lf 1482805) (lf 6862900449926877265948) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 8855365009061525962828) (lf 5436416017) (lf 5436416017)) (node (lf 139104127393965) (lf 882780301137838088) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84628054252200188107210760) (lf 3539327) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341787) (lf 8043555122140730982430) (lf 4228341787) (lf 4228341787)) (node (lf 8191327264458147414166) (lf 141296371875848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 9002902898769591320590) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014032031887) (lf 7600743184681767469072) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564849) (lf 9371765736944066543656) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 1125988427864424474) (lf 8389369947) (lf 8389369947)) (node (lf 9445872510601273245884) (lf 7453223280784909303834) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 891803993067012134) (lf 4765048839)) (node (lf 11879686309) (lf 9371729699350954491928) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 7896107282434980642868) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 141303619682414) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3539291) (lf 9076743951245441122378) (lf 113811198828687)) (node (lf 12685058213) (lf 6862963500321660567580) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 8855392031758801862734) (lf 185823505596499) (lf 185823505596499)) (node (lf 13503584177088541343790) (lf 1098953083654619144) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 50029859659787) (lf 954870333855924252) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094074909) (lf 7379535385880762466334) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 1157533965415399438) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 1125977980356378638) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 9371765723749927010320) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 8043744278822639026216) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 882796797234806822) (lf 14832738461) (lf 14832738461)) (node (lf 1056895) (lf 7748515301152875118618) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261243017) (lf 3506477) (lf 9003074048749571244070) (lf 110512261243017)) (node (lf 96768768655502) (lf 7600896311467144855576) (lf 96768768655502) (lf 96768768655502)) (node (lf 15906480325) (lf 9371927874227233570870) (lf 15906480325) (lf 15906480325)) (node (lf 136355549839560) (lf 639585921259388936) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 114910844559497) (lf 3441009) (lf 1108019656671527022) (lf 114910844559497)) (node (lf 12819292311) (lf 7896044218846057807900) (lf 12819292311) (lf 12819292311)) (node (lf 14564368595) (lf 9372081014206750490710) (lf 14564368595) (lf 14564368595)) (node (lf 2023667) (lf 7305604285601620901902) (lf 2023667) (lf 2023667))) (node (node (lf 981886983818403978) (lf 900827139535339566) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341815) (lf 9298059819944828796958) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195851) (lf 945844442500841494) (lf 67626341195851) (lf 67626341195851)) (node (lf 1702428837122097210) (lf 8707610882799672016918) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 125356406571173) (lf 6420169582758764707864) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026937276964839618) (lf 8043699245025388494892) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967070879) (lf 1157562554328760358) (lf 14967070879) (lf 14967070879)) (node (lf 3293443) (lf 1125984577426145306) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10403045515) (lf 3195205) (lf 9076707919149887209540) (lf 10403045515)) (node (lf 11879702673) (lf 9150512885654113337368) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441600868396) (lf 7453223270889304653832) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825541145) (lf 9298140883638609985564) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 725164211529007112) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028021) (lf 7748380186566983991310) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044242358287) (lf 1144026468625399884) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325175) (lf 9372080983420424912926) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 891801247240732698) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372076526007534436538) (lf 7748542320551616135190) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 22542605918217) (lf 8043492068447412797464) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 7600878309163263246382) (lf 48933166948361) (lf 48933166948361)) (node (lf 1056849) (lf 1157536168196784198) (lf 1056849) (lf 1056849)) (node (lf 3408145) (lf 9002893903664964468772) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 2483101701) (lf 3375389) (lf 9224480012531250675748) (lf 2483101701)) (node (lf 3959808045) (lf 6420241640352802766872) (lf 3959808045) (lf 3959808045)) (node (lf 1486237360156401674) (lf 9371873826633658515502) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1990891) (lf 1126010968322555978) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 3539279) (lf 9224317901636362715206) (lf 25840603766799)) (node (lf 11363716799950966136868) (lf 7822131141761518780444) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948559) (lf 8855401037858544992332) (lf 16174948559) (lf 16174948559)) (node (lf 9298240007368015970476) (lf 8707754990291166740488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715094462601) (lf 878294296514854936) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107355) (lf 7379481342685233922078) (lf 12685107355) (lf 12685107355)) (node (lf 9076798001593970114710) (lf 1157560353292206088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538391) (lf 8707773007988211138574) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122608365592719) (lf 7600761199080276983824) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548449) (lf 7896044225443127574568) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 1157533966891794468) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663423) (lf 9224110711864247484442) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 22541129293829) (lf 3408169) (lf 7748542329347709157414) (lf 22541129293829)) (node (lf 15906349229) (lf 7896017195049270280216) (lf 15906349229) (lf 15906349229)) (node (lf 59928551710789) (lf 9372080995515052818484) (lf 59928551710789) (lf 59928551710789)) (node (lf 909351) (lf 1108019657409740916) (lf 909351) (lf 909351))) (node (node (lf 927837191354318991) (lf 3440993) (lf 1126010965705211978) (lf 927837191354318991)) (node (lf 34638307581975) (lf 6862972507520915324956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1089990970819895490) (lf 9298239990318203011150) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 13577380161132323012656) (lf 9224479997138087886856) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10404369013426366930954) (lf 1135014318951071772) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107741) (lf 7896044219945569435678) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 88520216395790) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950812216) (lf 7305604289999667413014) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29140078370853) (lf 9371783738148436525072) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868503918762827780) (lf 9372080988917983051816) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376087631) (lf 909818394999078950) (lf 6376087631) (lf 6376087631)) (node (lf 2105599) (lf 7748524308352129875994) (lf 2105599) (lf 2105599)))) (node (node (node (lf 109962438312073) (lf 3424565) (lf 9076897053841562697766) (lf 109962438312073)) (node (lf 3288719405) (lf 7822320290746845429784) (lf 3288719405) (lf 3288719405)) (node (lf 44535523139599) (lf 7822320309438543102010) (lf 44535523139599) (lf 44535523139599)) (node (lf 136355549610152) (lf 7231799291609604079624) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14295670937) (lf 3539313) (lf 14295670937) (lf 14295670937)) (node (lf 16577388695) (lf 9297996768450533867548) (lf 16577388695) (lf 16577388695)) (node (lf 14295916741) (lf 9298276037806919712880) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 1279055281669775386) (lf 900827140072210486) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 4228309039) (lf 8043708244528061857822) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 141297311399958) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204713140411) (lf 7305793441184017317910) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 3154452519) (lf 8043483061248158040088) (lf 3154452519) (lf 3154452519)) (node (lf 5839118407) (lf 9371864818334892130348) (lf 5839118407) (lf 5839118407)) (node (lf 17114587343) (lf 1157536168062566468) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 7305658340891777351716) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11611021451) (lf 3342661) (lf 9224317900536851087428) (lf 11611021451)) (node (lf 16174686381) (lf 8043744270026546003992) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 9298140900131284402234) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057873101) (lf 9076536749378697986056) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985504407) (lf 3309947) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 6346436652957855711262) (lf 12416639145) (lf 12416639145)) (node (lf 103366625961301253300994070) (lf 882794046778015752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 9076545759876487626766) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52228882915343) (lf 1144027568137027662) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 6715425583125804515368) (lf 516157) (lf 516157)) (node (lf 138003407855819) (lf 945844442769276954) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 8707809041183276679190) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 97318121824421) (lf 9371657641756916432920) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125765) (lf 9371783754641110941742) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 108862456578118) (lf 1827025) (lf 1827025)) (node (lf 3522833) (lf 7748524313849688014884) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1543577607) (lf 3490077) (lf 8707745999584586399782) (lf 1543577607)) (node (lf 163831125213194) (lf 7379481339386699038744) (lf 163831125213194) (lf 163831125213194)) (node (lf 113813212455051) (lf 9298239972726016966702) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941733) (lf 141301337931858) (lf 1941733) (lf 1941733))) (node (node (lf 43433863536647) (lf 3277139) (lf 9224434995226674561094) (lf 43433863536647)) (node (lf 12685058213) (lf 9150296715071022415900) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 9298140910026889052236) (lf 14027432081) (lf 14027432081)) (node (lf 7584210991) (lf 9224263824355973709832) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269787) (lf 963877532842246168) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 9297942726354516951070) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 1157509776159227918) (lf 8120901719) (lf 8120901719)) (node (lf 136905775308983) (lf 8707809036785230168078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843104910) (lf 9297870661063897497616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 7822320299542938452008) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1157540563961659428) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711701987074490430) (lf 7748380193164053757978) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 9076707902657212792870) (lf 40133852274697)) (node (lf 7449468967) (lf 7600878297068635340824) (lf 7449468967) (lf 7449468967)) (node (lf 14027432139) (lf 7896107283534492270646) (lf 14027432139) (lf 14027432139)) (node (lf 16175112361) (lf 5534662808028219293704) (lf 16175112361) (lf 16175112361))) (node (node (lf 10035389090458612408334) (lf 3539297) (lf 9076861049233799479378) (lf 10035389090458612408334)) (node (lf 11437512784544570728470) (lf 6863008536317934354460) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 51132995625029) (lf 9298140914424935563348) (lf 51132995625029) (lf 51132995625029)) (node (lf 16174948529) (lf 7305586271203111387150) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407194837147) (lf 954870333990141982) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091067) (lf 9297996769550045495326) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 1107974028549603342) (lf 14564270233) (lf 14564270233)) (node (lf 16712130777) (lf 7231862349700968775702) (lf 16712130777) (lf 16712130777))) (node (node (lf 1315079681447600132) (lf 8855364976076177129488) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111747322053) (lf 9371729710346070769708) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 1157554857747251238) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 909811794506760218) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122891) (lf 3375425) (lf 7748524331441874059332) (lf 122891)) (node (lf 3288703017) (lf 9150485864056349065240) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 9298059835337991585850) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 9076473698983914684424) (lf 16846250187) (lf 16846250187))) (node (node (lf 116560313417880) (lf 3342709) (lf 116560313417880) (lf 116560313417880)) (node (lf 1515577) (lf 9150485866255372320796) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 141296773898254) (lf 16443416773) (lf 16443416773)) (node (lf 1675407239156768852) (lf 7748371179367729233934) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1279072875734892573) (lf 1144021519950659638) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8523341871) (lf 8043735266125826129950) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 738678859909857306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578791611) (lf 9076680872263355498518) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 100617059377319) (lf 6641539518842936737816) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 8855419034664868462636) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 107762944950340) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 747687705479266340) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13758734475) (lf 3490121) (lf 1126007667170328644) (lf 13758734475)) (node (lf 12550856885) (lf 9372026936926361485336) (lf 12550856885) (lf 12550856885)) (node (lf 5436465229) (lf 9372080998813587701818) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091621) (lf 7453232278088559411208) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100066162573463) (lf 3416479) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 1157533965012746248) (lf 122609976631495) (lf 122609976631495)) (node (lf 9150688575524852891828) (lf 7748515294555805351950) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52231030431767) (lf 1135024766928781398) (lf 52231030431767) (lf 52231030431767)) (node (lf 499761) (lf 7896017203845363302440) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 84669777584154) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 9076861016248450646038) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121824393) (lf 6715371531134182948888) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 7896107279136445759534) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810641) (lf 1107994370789785670) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 9076689887159191650340) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2617368583) (lf 3178789) (lf 9224254833649393369126) (lf 2617368583)) (node (lf 4094009381) (lf 7895990173451506008088) (lf 4094009381) (lf 4094009381)) (node (lf 8043708269824413548682) (lf 7379517383576880857140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443613413) (lf 1157559260491448428) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723245044522893318) (lf 3424597) (lf 9076897071433748742214) (lf 81605370723245044522893318)) (node (lf 16443154597) (lf 6862945485923151052828) (lf 16443154597) (lf 16443154597)) (node (lf 50033618231379) (lf 9372026965513663807564) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523735119) (lf 8707809033486695284744) (lf 8523735119) (lf 8523735119))) (node (node (lf 32437539397643) (lf 878304192388087836) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094124077) (lf 8043591150937750011934) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 1157516373229092878) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371822262) (lf 9003074035555431710734) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270365) (lf 8043555114444149587984) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 9298059825442386935848) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 1098968479837356068) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 9076545766473557393434) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760605869319544422404) (lf 3326251) (lf 9002956955159259398182) (lf 79791760605869319544422404)) (node (lf 91277957943850287122137102) (lf 9150404799263056248856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738507) (lf 9371864823832450269238) (lf 14832738507) (lf 14832738507)) (node (lf 16712081609) (lf 7305550239107557474312) (lf 16712081609) (lf 16712081609))) (node (node (lf 11879456911) (lf 3309935) (lf 1099008059236008044) (lf 11879456911)) (node (lf 16577405111) (lf 7379535384781250838556) (lf 16577405111) (lf 16577405111)) (node (lf 12544200349672429731908) (lf 9298140915524447191126) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16443662547) (lf 9002686725987477143566) (lf 16443662547) (lf 16443662547))) (node (node (lf 120409073901723) (lf 1135014319085289502) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 7822320294045380313118) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978123) (lf 882794047717539862) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827377979483) (lf 7231871356900223533078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125906229502117) (lf 9372062961325334003728) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 7822320301741961707564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 141298385141798) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 1062934181837635610) (lf 3227907) (lf 3227907)))) (node (node (node (lf 614411) (lf 3506497) (lf 9076689904751377694788) (lf 614411)) (node (lf 7583703081) (lf 9371864807339775852568) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929465414) (lf 9298086856935755857978) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 693629116787933192) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17044108140551) (lf 3449251) (lf 17044108140551) (lf 17044108140551)) (node (lf 8120639543) (lf 8043735265026314502172) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 137449759055994) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 9076536752677232869390) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684861595) (lf 1135017070347386952) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 9298140884738121613342) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 747682209196195866) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034555501134010) (lf 891795196973989910) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12215189671) (lf 7526983234382605828120) (lf 12215189671) (lf 12215189671)) (node (lf 117661570228418) (lf 9372026947921477763116) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056861) (lf 1126007669787672644) (lf 1056861) (lf 1056861)) (node (lf 3211535) (lf 7305793448880598712356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13758734493) (lf 3260747) (lf 8707773038774536716358) (lf 13758734493)) (node (lf 133053390700724) (lf 6346391615862070296604) (lf 133053390700724) (lf 133053390700724)) (node (lf 5436448841) (lf 9150548940839411433544) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 9224119709167897591816) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117659959279767) (lf 3539325) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622809) (lf 8043537107742221467678) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 1157554855733985288) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 7453376396575170412558) (lf 8523817079) (lf 8523817079))) (node (node (lf 86441664369572614550765582) (lf 1135039060579942512) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 7822239234749645635624) (lf 1056817) (lf 1056817)) (node (lf 9224371956382669815962) (lf 1098966830100152346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 9224480004834669281302) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11342766217) (lf 7600815246673852039192) (lf 11342766217) (lf 11342766217)) (node (lf 13490495625) (lf 7600977388355065577518) (lf 13490495625) (lf 13490495625)) (node (lf 2105561) (lf 945866983227408458) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 9224281854147646013476) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 141837671120900) (lf 3277083) (lf 1098968476817408036) (lf 141837671120900)) (node (lf 11342749833) (lf 9150341748868272947224) (lf 11342749833) (lf 11342749833)) (node (lf 50033081294923) (lf 8043708253324154880046) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925349) (lf 1157559258209747018) (lf 1925349) (lf 1925349))) (node (node (lf 112161730035856) (lf 3490125) (lf 8707809067571555745862) (lf 112161730035856)) (node (lf 64325524299813) (lf 7379409283991684235292) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 9298086866831360507980) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007368016167116) (lf 9076680864566774104072) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573028833030774792) (lf 878285499884830736) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8254906427) (lf 9371720695450234617886) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002144061571222) (lf 1098966828892192776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 9076689875064563744782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122608365592731) (lf 5829873768000938803216) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564833) (lf 7379535391378320605224) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 1157562553523453978) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 7748371185964799000602) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3260711) (lf 9002902911963730853926) (lf 1122313)) (node (lf 15906250925) (lf 6715425574329711493144) (lf 15906250925) (lf 15906250925)) (node (lf 44535388921925) (lf 8043681235024925491252) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369543845) (lf 141303753916526) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908618) (lf 3318163) (lf 1062960570116702282) (lf 783713206245908618)) (node (lf 16443154597) (lf 7379472334386467536924) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 9298140911126400680014) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 1107960283043577864) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 963877533110681628) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 7527109338470707314718) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 909815644944941070) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393785) (lf 9076897040647423164430) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319065) (lf 7600896307069098344464) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 9150548923247225389096) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 891803990382395425) (lf 16980353181) (lf 16980353181)) (node (lf 1056893) (lf 882790196742488090) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92369178460297) (lf 3359023) (lf 1098969576329035814) (lf 92369178460297)) (node (lf 104465417232526) (lf 7896044216647034552344) (lf 104465417232526) (lf 104465417232526)) (node (lf 15906611405) (lf 9372026953419035902006) (lf 15906611405) (lf 15906611405)) (node (lf 136355549839528) (lf 9076437670186895654920) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 1126034055449444462) (lf 7674638256168252850312)) (node (lf 16577454263) (lf 8043618171436002656284) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 9298239996915272777818) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 8707556835206096961550) (lf 16846315731) (lf 16846315731))) (node (node (lf 981886983952621706) (lf 918841538044854318) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341807) (lf 8043699237328807100446) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 1157540563022135318) (lf 52232909840411) (lf 52232909840411)) (node (lf 1702429936633724986) (lf 747680008897871894) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8855355984270085161004) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 891820489163980868) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 9076897047244492931098) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 3227973) (lf 9224281871739832057924) (lf 13624270987)) (node (lf 16174686383) (lf 9298086838244058185752) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 9371909862027747311674) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639371844329504812) (lf 7748371176069194350600) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10256632915856673923078) (lf 3219847) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120639529) (lf 9371927859933582409756) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 1157515273314795528) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905641074869) (lf 8707610878401625505806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696870935) (lf 963883583041880142) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 6641611585233067819048) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 1157533966220705818) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 8707773012386257649686) (lf 2072701) (lf 2072701))) (node (node (lf 89462576903014139050622984) (lf 8855148807692109463576) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12101460473106039095364) (lf 7600896323561772761134) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 106390194915959185433296928) (lf 945864784204152902) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440913) (lf 9076680879959936892964) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 4630585349) (lf 3391773) (lf 7305793449980110340134) (lf 4630585349)) (node (lf 1342104577880981514) (lf 6641611576436974796824) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1486237360290619402) (lf 9150566940944269787182) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1925315) (lf 1157562556744679498) (lf 1925315) (lf 1925315))) (node (node (lf 43432789811215) (lf 3162451) (lf 1062958371093446726) (lf 43432789811215)) (node (lf 12416622757) (lf 7895918118056491204636) (lf 12416622757) (lf 12416622757)) (node (lf 14027448465) (lf 9150548943038434689100) (lf 14027448465) (lf 14027448465)) (node (lf 9298226494919463764140) (lf 891787500392595464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416393353) (lf 878297595049787416) (lf 12416393353) (lf 12416393353)) (node (lf 16845873339) (lf 7600842271570151194654) (lf 16845873339) (lf 16845873339)) (node (lf 1777753) (lf 1125988426656464904) (lf 1777753) (lf 1777753)) (node (lf 136905775538359) (lf 909805197436993550) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7010483411371519295630) (lf 8043483056850111528976) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105533) (lf 8043618178033072422952) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 909817295487451172) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 7231871359099246788634) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 40133315338245) (lf 3424553) (lf 8707773021182350671910) (lf 40133315338245)) (node (lf 1062952877965025444) (lf 6863008534118911098904) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12249124504285802504266) (lf 7379535399074901999670) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 974919) (lf 1157560360539963508) (lf 974919) (lf 974919))) (node (node (lf 1187857) (lf 3473761) (lf 9076897073632771997770) (lf 1187857)) (node (lf 65425170161687) (lf 7379481341585722294300) (lf 65425170161687) (lf 65425170161687)) (node (lf 1089990970954113218) (lf 9372026966613175435342) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132188794928) (lf 6051207674188580175886) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10404369013426501148682) (lf 878304192522305566) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685107381) (lf 8043618172535514284062) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 78073983516686) (lf 16711885013) (lf 16711885013)) (node (lf 13872528070710259286072) (lf 7748326147769501958166) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1315079681447624741) (lf 8043681215233716191248) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459208065542299652) (lf 7600842279266732589100) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604059) (lf 1157536166049300518) (lf 8523604059) (lf 8523604059)) (node (lf 2105597) (lf 891797395997245466) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900812294652559497) (lf 3359031) (lf 9224471006431507546150) (lf 900812294652559497)) (node (lf 3288719401) (lf 7896107267041817853976) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 7896107285733515526202) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664285675688) (lf 7305586267904576503816) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14295670941) (lf 3178869) (lf 14295670941) (lf 14295670941)) (node (lf 135802505322647) (lf 9371783744745506291740) (lf 135802505322647) (lf 135802505322647)) (node (lf 16443416787) (lf 9372063014101892137072) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867093) (lf 7231862345302922264590) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279072873855819802) (lf 918841538581725238) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 4228309023) (lf 8855364983772758523934) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 1098966829831716886) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067229371) (lf 7453367393773962166294) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 2751782919) (lf 6198817661073102192664) (lf 2751782919) (lf 2751782919)) (node (lf 5302181895) (lf 8855364991469339918380) (lf 5302181895) (lf 5302181895)) (node (lf 14966972575) (lf 945863684692525124) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 7453232293481722200100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13758505099) (lf 3342663) (lf 1062957271581818948) (lf 13758505099)) (node (lf 11879653521) (lf 9150548914451132366872) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 9371927876426256826426) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057873069) (lf 9224110701968642834440) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171548823) (lf 3342715) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 6420223629252828135454) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 1157532865501102088) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040563618513108) (lf 9224119712466432475150) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 52231030431771) (lf 963886881576763476) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 7379508369780556333096) (lf 516153) (lf 516153)) (node (lf 120410684874907) (lf 1157540563290570778) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 945838392502534166) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101716168335525) (lf 6346436649659320827928) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512069) (lf 7527172397661583638574) (lf 13490512069) (lf 13490512069)) (node (lf 2105567) (lf 108860309094470) (lf 2105567) (lf 2105567)) (node (lf 3162391) (lf 8707755005684329529380) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 2617319431) (lf 3359007) (lf 882796793812254758) (lf 2617319431)) (node (lf 163831125229578) (lf 7527055291976643887128) (lf 163831125229578) (lf 163831125229578)) (node (lf 129207314800843) (lf 9372026949020989390894) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007269) (lf 1157560358258262098) (lf 2007269) (lf 2007269))) (node (node (lf 43433863667727) (lf 3293523) (lf 1098987168515080262) (lf 43433863667727)) (node (lf 1548469) (lf 9297870667660967264284) (lf 1548469) (lf 1548469)) (node (lf 16174948553) (lf 9371927886321861476428) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574799) (lf 7748542312855034740744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17044376608779) (lf 878288799225069596) (lf 17044376608779) (lf 17044376608779)) (node (lf 1126004373065261210) (lf 9371729702649489375262) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 738678859104550926) (lf 5973401625) (lf 5973401625)) (node (lf 140204310421719) (lf 945833994456023054) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140627843072142) (lf 9371657637358869921808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 7896107275837910876200) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1157554857613033508) (lf 14832853197) (lf 14832853197)) (node (lf 140204578693311) (lf 8707610884998695272474) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40134926016521) (lf 3244331) (lf 9224281855247157641254) (lf 40134926016521)) (node (lf 4228243471) (lf 7822239225953552613400) (lf 4228243471) (lf 4228243471)) (node (lf 121509793849541) (lf 8043681236124437119030) (lf 121509793849541) (lf 121509793849541)) (node (lf 16711983305) (lf 6051171642093026263048) (lf 16711983305) (lf 16711983305))) (node (node (lf 82209907429036952849072136) (lf 3178861) (lf 1108000964973805650) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 7379517370382741323804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 9371927890719907987540) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597390000) (lf 7453160223793056235534) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407060603019) (lf 963877533244899358) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685058221) (lf 9371783745845017919518) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 1157562552718147598) (lf 16711884953) (lf 16711884953)) (node (lf 16712114393) (lf 7453223278585886048278) (lf 16712114393) (lf 16712114393))) (node (node (lf 99517413531813) (lf 9298140877041540218896) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 9371765739143089799212) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 91266847391777) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 9076707896060143026202) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033287691) (lf 3408193) (lf 8707755023276515573828) (lf 5033287691)) (node (lf 3288702993) (lf 9298059816646293913624) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 8043699252721969889338) (lf 61028197556239) (lf 61028197556239)) (node (lf 137454793089226) (lf 6051225685288554807304) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 14228553880) (lf 3252619) (lf 14228553880) (lf 14228553880)) (node (lf 3825655861) (lf 8043699236229295472668) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 88521021857818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675407239156768820) (lf 8707601871202370748430) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1286299) (lf 981891933633462330) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 8043744273325080887326) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 1157515274522755098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578660539) (lf 7453376400973216923670) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100067236446375) (lf 6715326495137909162008) (lf 100067236446375) (lf 100067236446375)) (node (lf 963883583378350274) (lf 9298140892434703007788) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778321) (lf 141300398407748) (lf 778321) (lf 778321)) (node (lf 3383707) (lf 9002758795676143108132) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11611119761) (lf 3162443) (lf 9076897070334237114436) (lf 11611119761)) (node (lf 16308953269) (lf 9372062965723380514840) (lf 16308953269) (lf 16308953269)) (node (lf 5436465225) (lf 9371864833728054919240) (lf 5436465225) (lf 5436465225)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117658348617879) (lf 3441021) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622837) (lf 7379454321087469649950) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 909815644542287880) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298262528114529304756) (lf 8707745986390446866446) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52231030431759) (lf 1144031966183538774) (lf 52231030431759) (lf 52231030431759)) (node (lf 1056829) (lf 8043591156435308150824) (lf 1056829) (lf 1056829)) (node (lf 9224371956933029675162) (lf 88521021702170) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1098960780236013590) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11879653543) (lf 6862945483724127797272) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 8043681231726390607918) (lf 14564270279) (lf 14564270279)) (node (lf 2105565) (lf 1157560357452955718) (lf 2105565) (lf 2105565)) (node (lf 3375385) (lf 7748542328248197529636) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 4764852231) (lf 3227941) (lf 7453376409769309945894) (lf 4764852231)) (node (lf 7315234853) (lf 8043564126041450856472) (lf 7315234853) (lf 7315234853)) (node (lf 8634004080183119200394) (lf 9371765743541136310324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676933) (lf 1157560360003092588) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124972175) (lf 3539285) (lf 9224480031222948347974) (lf 113810124972175)) (node (lf 2007221) (lf 7379454319987958022172) (lf 2007221) (lf 2007221)) (node (lf 1522266157846528083) (lf 9298276018015710412876) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8523735087) (lf 945830695921139720) (lf 8523735087) (lf 8523735087))) (node (node (lf 50029725442059) (lf 900827138327379996) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124061) (lf 6863008537417445982238) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 882794047180668942) (lf 8120901705) (lf 8120901705)) (node (lf 1117028513516011702) (lf 9076861011850404134926) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270361) (lf 9297933711458680799248) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 9371864816135868874792) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 1157560355171254308) (lf 16980353237) (lf 16980353237)) (node (lf 1153061709118423230) (lf 9224119719063502241818) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 92919001391241) (lf 3391789) (lf 9076743931454231822374) (lf 92919001391241)) (node (lf 97318524477583) (lf 9297978751853001097240) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480331) (lf 9371873831031705026614) (lf 15906480331) (lf 15906480331)) (node (lf 16712081577) (lf 7453124191697502322696) (lf 16712081577) (lf 16712081577))) (node (node (lf 97316511015049) (lf 3342703) (lf 1108015258624966764) (lf 97316511015049)) (node (lf 101717107859607) (lf 7527109337371195686940) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230546) (lf 9371927891819419615318) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007283) (lf 9076473702282449567758) (lf 2007283) (lf 2007283))) (node (node (lf 837756402579759242) (lf 900827139132686376) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091053) (lf 7896107270340352737310) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978075) (lf 1157532866440626198) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979451) (lf 7305658333195195957270) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 98967590600869) (lf 9372080975723843518480) (lf 98967590600869) (lf 98967590600869)) (node (lf 954875284611965122) (lf 7896107278036934131756) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 1157559255793827878) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 9076861018447473901594) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171595) (lf 3522881) (lf 7748542345840383574084) (lf 1171595)) (node (lf 7583703057) (lf 7822347312344609701912) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 9371873833230728282170) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 9076491713382424199176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 3473785) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639465) (lf 8043744272225569259548) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 725157614459142152) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104664576181) (lf 7231871352502177021966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1548445) (lf 1144024269602144328) (lf 1548445) (lf 1548445)) (node (lf 17114325179) (lf 9371927861033094037534) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 1157516374034399258) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034555501002938) (lf 9002902903167637831702) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12215238823) (lf 7600770210677578252312) (lf 12215238823) (lf 12215238823)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 1157562556342026308) (lf 729169) (lf 729169)) (node (lf 3244303) (lf 7453367401470543560740) (lf 3244303) (lf 3244303)))) (node (node (node (lf 94568470151306) (lf 3293515) (lf 909835983762571334) (lf 94568470151306)) (node (lf 16241836212) (lf 6420178592157042720796) (lf 16241836212) (lf 16241836212)) (node (lf 7583965261) (lf 9372026963314640552008) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590605) (lf 7305793433487435923464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9150341752166807830558) (lf 1531963) (lf 1531963)) (node (lf 135804116164759) (lf 74774172934152) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511255) (lf 7748524301755060109326) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87421577519247) (lf 1144046259834699888) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 7896026211044618059816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 1157559254988521498) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 6125057707475405668378) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 97318121808009) (lf 7822176175558769311768) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399305) (lf 8043699246124900122670) (lf 14027399305) (lf 14027399305)) (node (lf 1777825) (lf 1157540566511796298) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 945846089083928612) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p33234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4540068feb0562182436490371ffa077c14d81c504f608a41ad83169fd700ac00180011b230aa407387f10f7620d410b43dd8006086410742b1a26a018c00485870242059401580b303420034001800104fe0a6c6c88217106a1eec3ee87f1013a03a422585ad09b20ac41ee8feaa26f0a0c13f832f1fe63f3c7fe8d931b1e0c4c148839d04c2075e13481d6a26b04840a48165005602bc007800d0006000403f8219041e20d43dd87dd0fe2027407382a900160e7c1d083a3074a184489a854d08a2415289acff31fbd44ce0d1835d031d44c60018001013a102c897c7dd11ce21e2896c0d901a20ae488e512b873e002a894c4a3224f1034892c87b1125448e45388eca243103c2a9887905fe1eec14187f10552039a88fc29b01b203440e1853105f2044a445c32d111544762988112a1230e8c005505b91ae1f7a7f9c29b04fd3fbe26f84db0bcd3fb648088509fbb0f747f643d787420f5a474c42508191e563d285b90f2922de3d2879491171e9c2c9837f02aa215c413c8f5101d1ede3d586ad0ccb0dfc46388c910b5177626684ac8aa7000c09788070f8621f420744eb91ea230a26ec89308bb235c47442b189c613742a982ab8bce228c48088a8829705240b2802b005a02c405981a100060004119882705520ac42ee82ab06ee0c04192832d0296083c419883510721edc3dd87c3116e233c3ee87f1100e0274074812f08960f342d984d90c5a117427586648fdf18943094665815e003c00686650fde222c005839f07423f72446c6c50c25222e115800b073e0e8482b47ef801201d41ee87ef11163fcc14f84d501b1222e1158627212213541e24665810e01fc332800907b913ae36b86db0a2a12742f384eb1152240445046658fde11143328fee8fdf417482d87330d8a1c7a332c4450c4e1fbc848445d911a199420386ad08ba2304480888aa2370e841ee42ab82ca0aac17f8309005a00ac119882705620aa4006911984f60a0c36286c90536403288bc833055b239445b42ab8bba00b401581650466209c15682ab056202c405981a100060004107883510721eec45d87dd0fe2201c04e80e9025e0f342d9862d0b0e0554406880f0fae1f3444588a110ae11741bf854d0bc213aa468c61b0fdd223600182130cc720cc3db88b70cd11776016802b02ca08cc41382ad05560ac4154814901620684057800d04320ca488982890bba055440788130f9a1f4442b884306fe088c3d387a90f56021c44684250cc622e43df88d10dad445614d81c4911b1eac3d380af010e1094446828305fe441c4198e2d8f6e22dc331488d8d7e1b1471647ef854e07122eec165005600040168233104e0ac415582ad0fde03a4194800d034202c405985d30bb217742c3858d0b22164c1bf885510ae216c3eb87cd0fa2228441f88c7044618b431986ad09d6198c25188b711ca223a3f7c329001a068405882190466052405980af000600043f787f10fe61edc3dd87bf116e20d443c87df013a18b43198217024222340aa880f10261f343e8885710860dfc11187a70f56198c2128086911b174c2ee859106fe43cc42f845d0faa2232889c84b109a1f343e7885710220dfc2ee8154904f00040e980e7104e1fd645d87f4a2231ecc3d787ad19661a64656510f87320e2412150f7a1ee103a3dec7bd000d443602e9109881e43b410b510780aa08cc10b483da1ea20123e5c7cb10791f1e41d87c5800e1f1c3e250d1881e43b48674d4391ce1f72448c8e7112121ee46b887a97c71ebc3d68be321a2350c3ad50e7802206d2868cbe30f5e1eb429c90e7220e4424304875d05fe18b46bd8e151bae185470d90d10c2e3892885c011106f20dc0d887bf103d434602c84b70946224c3df88370c364342411c7cb104544262fb85ef21ce15d41d18be31a86184a883c5f70bde439c2ba83a317c61864882c6c90c25440e1d1843b0789440640e8832a1ff218c44750d7800e435c0da4897914e225a87ec8bb1129350e3608d42a1f70fbc32250e78d8e439a6fbce27089e37da40ec8e5103943e620690f7800e21ec87ac8d70f7943ce02e840ca1e300440d850dd8f621ebc14e86f097671ecc3d790dd176543be87283aea1db20ec875c8a710fd43a6216840c97c71ebc3d685f70bde183432a8be30ebe15d4873c62d0c66350c8718df0a1cb21dc431c8e510c5438e3d887ad09f61c6a870c05f017602aa86fc3b5089143763d987af0cbe198460a4bb39766196c5d84be38caa194430687b10f5a1d645f1871d1a85436e0d990d9800e435e40e88e50f6943468698215043e366a6a8c05f00152f8e17f860d0c0e2f8c6a8862d1af535463d687b1038e0e541c480db05a61c6c26c90d121ae13ec6a890cf80b2085a6a8c8370f7e224c31690cf1aa21292868d0d7046a381470d87b100b21eb438d84d90f6613ec6a890d1094a224c3df864510f60fbc206842d1bad2f8e303860d0f5e1ec413a86f117c6435a86ac8d7106d35466bd8e050a9a38526a3c6331be12f8e5f18d438c6218b47134c0f8cbe19846634be3838e0e241cc82430f621ebc3d6871b059a13ec6a88d3b1a8643546a3854d181e30443688be2a1af18cc3168df0904b239c41250d5846a3532869c059046a085a868c7b10f5a4344165871ca1a3385411a8db2a19f3854165862d1b654336241825d0d59) (ReplayFast.packedGroup 6 0x39e3d58323000600042d485cd0b8e27b44f183550d3245bc07387f10f76200c1068128a2df0b5c383916d86fe22dc8b5c85522d3240447f5167891618148b2c52d01ad458e006800300021e8c3d687af0f6227b44f589e9064e1b44171828d10961f3442b837f06960d4409480e722c3200c8afc8e70fe145763d187ad0f5e1ec44f689eb13d20d5489dc32705c63f863688fe4831f009c006800f034202cc058802d005600bc08a816502962c0c06d80890346063c0c8836306ce0dac7f083430bd617b42e585cf138a2ce45a287a50e56272c525913b13e202444fe4a4b942a0244525513b870a009c89d915b83be082a8aac7010e0e29ba801d0030a9a3ff289dc0cf004e06ec896911b080544b61cf9113a25601cc1e2472b86360b5c1bf872b0511403647a884a968b28940488a68967328440488a349397283c0488a2a938b271404889ca9607036c04481a71fd6143c2f585fd0a6214d429b852b03222bdc59f8b3d16862a1c3d480c916361b4c171823709ce16242c58b39168a0d041ce834300fa2c0c1918fe5851a0dfc395c84b11ea215a273c7a90982226c3e688ab11b2179c273872c846f09a41318b0303ae0c8c146884b0f9a215c11b837e8297059408a80db005600b405881a1011200340a5873b0e560b541c1838b1fe63f944e782f305da27544eb9113062e22427f2c38b07060be489d831715e92016251812f1126235c402472b804e00ac06d900d02ca00bc006800f034202cc016814b0e56276c4e78fe522a2190c14d873b0292034c89689e9061227641ac835f04f2275c4f6871d0e023f9a896c3890702134c26a91550f020cb44f54fe5804e00ac806814901a244b41978fe4a25b1cec08a912ca2b3362c6c4839ca25b0c5c7f2c30913b11cae39d814901b63fac28785f30bfa14c429a85370a5644b406c8931167e2cf45a183810b1a1ea414d91571fca1b34260889b0f9a22ac46c85e709ce1caa7f2c7811fca1b3c5a251578c320f0a8aac4d3076a13544ee859102aa204c3e88885086219643c289eb0cb6454e32089e68d1f19443475151829203428a7c313058645363648282a297190c4f451498ca21a2a896c14901b63fac896850f0a6214d429b852b16062cfc59e8b43065216343d48155101e20443e687cf115622747f784bca2270c948895147876a135a6d0cda11b460e728a2c1a71fd617f41ce514382aa0a3440888dd109945063608612a01b045404481a3201a063a89fc0750015403608a8fe10242403289ec2f301a144ee18f82d505ea0be41778af115e6444e1a29113051144de32891358c2a184a896c1a71fd617f4298853501b22bdc890c33704d20e7288ec6210c4e1122806c387011206441b385eb0b8a173c7f58a1f0122298a7f9c1a3031d3f861c3808903220d741b385eb0b9e3fac5ceca450122284a448caf505f227623eec81506fe1f4c42e47c3941244e45ce44138826184a2eec3a100150f7606885dd01b1075e586913913a5052e0eb814902ca036c015800d004e00040a586090d8a1b2436583dd201a400c27280e9094a22443f843dd8536034406c81c305f217720a5c1d70292059401580030002052c1ee809122410f7601580af000600041ee82a901ce1fc43dd883510f21f74001821904250f76057800305060bfc09788070f8620e443e87dd05fe0f723eec8e9010d052e00687dd1fc2018c896800d0fba3f84031814b1f9e075c0b28ff305963fec3148ff89fe7000c14182ff025e201c3e18839042d3f863ee800f001a44ac8488fde8fbb075c0b2802b000600047f982a901ce1fc43dd8803025e0bfc107c29b0501075e0a5814901b6003401381d70a9a083c30486c90d96400c820829b0386034406c81ef0bbb14c47f5420f83ae153410780910462048429c814b0292059408a80db00560224007800d004e447400491350bba36247e58fe1095a13140ef82b905863fac0c780d104ea27622eec091046200ac057800d000600043ee85dd03be3f4289ac16502920484107809103ae00ac057800300023fcc3eec2a901ce1fc43dd883510f21f740439131884a102a88fc29b01a14476057807f0102086421280031c1b102c158d0ed0429075e10782310296052406d800d004e075c364911500c640dc7068ffd223e0ac288ac61100150ac681b8e0d03b20a6c0f7911c83af083c090814b0292059406d800f001a009c0eb806305624454896c2391ff144567f991150c4e372c808911f853644b288ec0d1223a0362158c02b001a000c0008219056244da7eec61f0c251f7610c8d9083af083c090814b0292059401580af001e0034001800100fe020410c87dd0562075a6c8c0030429075e1188283066236447ef8fcb087e075a6c8c231087611147e781d783ae08ba3eec149015e01fc10c812102ca00ac00180011fe60ac615480e70fe21eec41a8214841f052406d800d004e0ac42a6820f0c121b243658e19223e400a107c12102ca00ac00180011b220ac42a691350012048429c814902ca045406d802b015e0224006828304fe44cc1078087084a3fcc0018001042e44c441a844b08a21eec3f880e909b212bc7ee420f805e00ac01680270006000410c80752276101c04e87dd0f7620d4107513b95f2277459c82f32273069c29a81129fd7069c08942b1a26a018c090814b02ca)) (q (ReplayFast.packedGroup 6 0x1e4c47fc8ff0fae230435649cb89161774238418790a22b541b5836706c60d740a580e7005e00ac05881a1001e003459c8a4b168a2e743d2874d13962a9c2e581870c86455439080cf03773ea47c581bb22592a9e42881a301b602240ab8190938b056c302485195aa0dac1b3836306ba0e241a1814b0346039c017802b005a02c40d089c513f2270c50589f713ea27c43d2831f012205344fe880d101e173c24587d70f9a214442b837f05ba281c18585330e861cfc3028a030b3228224e2cad506d60d8c1ae838907020d0c0a581a301ce036c017802b016206840448aa716fe27142e78b77032127161b5836706c60d741a189c496ff272452c8a4314621e9418f814d101a203c3eb87cd10a2215c1bf82dd14aa0c2c39d87430e7e294452b86e50b321e025bbcb770a5a034a5bbc48b0c0a01840a2859501a527160d08b3914962d145ce89c50f4a0c7c0a6880f0f9a215c1bf82dd0c8629940488a209007200c52c4b7387da11aa56ac0db01123fcc0ab8ad495f707dc1694a738506446435f86c90e861cfc3c08a7295f30b4c576c6c505012b5606d80890346065c2e885cb0b8a17bc2f485a90296039c015802d016606840078aa715aa270c5058a0314021e942c3874f029e27fc406880f0fae1f3445188ab0bce3fbc28a8555140e1cec3a1873d0dce27dc504832f0f012b5606d8aa7015e02247f981a3032e17bc568d121156f018403f4a778f4a1ea453b4aaf8faa22d2553c14b01a12a86371878090071e94144ca3114521d34521414b8346039c06d802f005a02c405981a10112003c006802702960b541c1839105ea0be417782fd1fe6065c2e285cb0b9e174440182890266032c5508aa70e9a2e045bf874f16f92a9e5c68b8f0e9e2e2a550cb7716e61d3c5ba484583ba0902401c7a50f522eaa144c0e7005a0224006824705111fc63e788da8f77053c1bbc5e7101e23d4455428983420ddc3dd8325029a20443e7884d05111eee550809115350dde5b3809116e1052e0d180db1fd6143c2f585f30bfa14c429a85370a5606440cb834306ba0d8c1b3836b06ee04d406487bb0fba052c3d287a91901052e3f88581029630943958c348fe3309c3958c368fbb31ec6118c330f521caa3ddcc530f5231346278c510e9f16040a5437786860ddc5c38b9b16f22a7c18f87a905ba12f63ee814c86ef03641bb8aaf123e2adc5688ad5157a1c0c25e81b7041a2a9a25ed1570e423f9a1bbc38507020ddc0a6880f1022204c3e687cf0fa222ac44e884322b606dc153874f0b1a12f426087f10f76088c32c820d0f0a2fe43678bfa8f772efc3dd8bc08fe3313c62987bb8f523fba3a7cbbd189a08345f94377870a0e041b9831f065a0ca46268c4f18a631545dc858d09ce06dc366820b229e1e02157c57f0b3616844f289e1029716ac8c040e7834202cc058802d005605940a580e70112036c08a83831fe60abc4e782fb13d20004001800d05e6275417689d70f521d3409488030f761fc40748515112227041ca838b05aa0ddc0c786cd0da61b444f089eb0b421e043a7827e8e9b0d143954377834202cc058802d005605940a580e70112036c08a83831fe60abc4e782f313aa2704191917913a10abe16a800f001a000c00082f505f20bbc17e8a7b15e62bc457f80cb15f61b4c28d818f06460c6c576812900fa200c57c87bb0b121fc427380e8831f1ea4146884b0f9a215c46c837f055e1cb2073c0e702ca00ac013800d001e068405980b1005a00bc08a814b1606063c4e089db139e033c4f0917b13a245cc4ee8377108a454a1bbc0af22e6009c006800f005600bc0d080b3016200b408a816502962c0c0c789c10e9a039c8bd808300c6058406789e113ba16244e880db000600041bb831d0656276409489eb06be0d6c40189ed03ae1eec04887f113be03a42da918113ca17043a98578a2e705940158027001a003c0d080b3016200b4017811502962c0c0c789c1121645ca8bdc16522f1039e013800d001e068405980b1005a00ac017811502ca052c581818f13b6036c3a689d522ee075c04889df071227044e7917b13a2190407389e6a303144424e85e7097a45fe455917d91ea226a458c7d31162179a8bbc35b22ee27628bdc1650056009c006800f034202cc058802d005e04540a58b03031e27048bcc90b00e2002a8bbc34306c20da44eb89ed22eb1e9439551638656459a3a6c1650056009c006800f034202cc058802d005e04540a58b03031e27048b18339034a276c4e7890b019e27848b889d110820e7413889e70e9a21148b989dc908b162432f8844a2e701cc005474d804e00ac01780db005a273c4e08339034a0e7413181d704e2279c006800f1216276c067917113a227840018001063a0cac4ec812913d6200c2d387bb0fe203a426c829f053609e43c084ab0ea61d344f289ed093a1a647ff48418f5e1ec43d989eb13d2279c2c5832b0d9e146c32e84c10446227446e8840a2e30ce413481b700fa45648b7c63b0789458e0b2802b004e003400781a1016602c4016802f022a052c581818f1382057c8b151678b1e1984422c22308622114443c8b3110d458e0d080b1005605940a58027001a003c059802d005e0454581818f13aa458c4e081a513b6273c06d839d04d209c413189d113ce075c04889df01cf039c0d2816122cd) (ReplayFast.packedGroup 6 0x1d0c50444bd834a0ccc1ac839c89530d5417187a904d209c44e889e706461a648b64279891606942e383d50c0a100c2d085a522dd061e4ea81a522ba190c4f487a905c6122c4f18515030e278436984e70e9e15fc53989e4830f27a44eb89e30e06122c0d285a10c0a173439081571f163ea489583b900e2071209cc0db03423fac89c80c90196143c2f585f30a6e14ac09c808d02e2061c1318729097a09e425482d705c630e225ec36103aa2be2254c279095212f43d48c7d01ca30e2394c33306b6451225ec72b0fba0c6c61c86d31fc912a661780e5189d09e660e80e51849061e0d0818717e62fd44a28be117f21b4c17187a909ce1d3c2c48bf717de10440ab8237895215d209cc0db1fd614ac29b80cb019244e40a48b3f167a2c0c58d8b430da6056417187a9046e1d3c8a28b41068604e4592831b1fc9053e09880e7005e00ac01680b10342053c16a8279097a27e457b8a9f05ea0bf40b88b6f0e522e6a25ec2d505e60be417d8a2913b627243dd8a5484f3053c1c8838305aa04c4073802b005a02c40d0808904f2210c4e789c3011a05c44f889f7097a0c944f982eb108927de3d487ab140e18f4502484385aa022417a82ef05fa210c1c883831089274e30d81c287170e2c1c1831710a31b2413f48438342210c046817116ce2a6c3948b6a908729ec5788aff15e62bbc19287a9069a12f23ddc1710e530c943d484bc882f024404789d284f3053c17c913c829f04c407380db005e00ac01680b30342009c0a7827913f22bdc54f8feb02e6143c2988537172a2e6c2c687a90f7509e60a7813101ce036c015802d016202cc0d080af0112003c00680272272273c046817102e6023c4f8827913f90e061ad839c84f3036c89c89cf01b644e420b838100c209e4069441789160e1c1c4836113ea039450085270b8e0f54302840308d6186426991028703036c89c89c301a20e044fb831f029a203c40987cd0fa2215c455884301b644e44e180d1070227dc18f848b01a609e40318a4304c2214403a841709aa27ec3d187b11afe16441bf8a070e52179a521c9ef010e088c1da859d0cb2112220bc06309160984428833700ea105c1ce84cd13f611ac6b68cd70b220f547f78a0087030cbc069829b1aaa355c7c0839d076a098404342798a5a122c2ee8081076a100a0a7c13101ce00bc01580b1034202240a7827913b602340b88a1501a2290c1c0838906d20d6c1b08b7e94170184005427995a22934505814f0262036c017802b004e018413c4a738b82181213cc089027e05041ad827914b329cc5284a31873e122c2e08a5914621814208852d07892b465268a0b029e003c0068ad095ab16fc3024ad1815e2b4406944178bde17c41ce42798b82122c2ee846b0746105c31d82790c252b460308ab7010209a40db8337076a4562553c5c109162a86208846e94e7024404781d694b316542cb83c494a712442ee85c1082211aa401c36906b60d844014a5193be023450c4a4f90ae0dfa428cd631f0235844284a0b829e04c4073802f005602c40d0800d14160d0c1c08389149e276c0468a1506d20d6c1b08b7f1005293e5268a0b029e039c057800f001a009c06983850112293c1ad836114a2294c7c04a4f949e034a529c1f3048929461c2838907020ee426984d5076a021c0db820b045e0a0c8a786410c1a1e043434a4f949e0a6c7c04a4f870a0ed404381b704160b0c8ad4a4d829e0342525c0e51469282e0a78131005e00ac0448a0b13b6023450a8a4384c6091a505c14f01ce003c0068a0b01a128c62458b730c09282e0578a0b01a528464eb808d1421282e5058a431aad282e5058a31010d290e6b181b7076a021a518c3b51f02358415282010739282e0db8d5522412146114839c829f04c407380db005e0224007800d004e3fac2f585fb0a6214d4295814f10a2290c5188a0b0015290e0c3835b00c204fa428c14b05360362254c4a909561b1c2bc414f804e036c7f585310bfa069c09880e7005e02bc007800d10a2053a518c3a1074611aa0a7cfeb0a6a14c42fe81a7015e022451880d9029e061a505c00900d2282a518cfeb0a5614d429885fd0bf617ac0d380d9224201fc004806314170f6c235485195a203620c3c1870122023c5864187967602345f8414b9f020e7c0a5414fa242098c03f80091fd614d42989145054a052e8ab8f80826b0e7c1e1413181ce036c017802b005a02c405981a10112003c00680270346052c09a82d507063fcc0cb85a90b8a172c2e8814f026604c40c38a0b140628044fb87a506961d0c42882f105d6281c4f986ff063628263c889cba2d60dfa428ca0b0f4a28043a789ff13ea1d3406789f2830f068417982ed1006002c2f685eb073e0e84201414f81b602240d18383032e17442e585c50bd216a41ca838b034244f44e18a0b140628043d285870e9e053c4ff880d101e1f5c3e688a31156179c7f785150aaa281c39d873d1542282209dc13b001504d60a581a301b600ac016808915aa0d9c4288135121a27c404889fd0b9e0644098800a826b214456a836b06ce0d8c1ae838907020d0c0a581a301b600bc01580b101660684044800f001a061c2e78191026204d44e58a59148628545188a510f4a1d0c0ad8a4b0c0a293452a870114e529362978529149a1d3c5274a4b8b5e1e942468a530d32))) (q (q (ReplayFast.packedGroup 6 0x1ea428d86d30b021eea11bc0e517022db45be8b830b02146c36984e682b32e845b88b7b0f521d3409c8b8882970bf417782f905ea2bc45798aff0f521d34448813982ae0e2a09bc14f0262039c06d802f005600b405880b3034202bc044800f001a009c09c814b139e27e4046817102e6023c4f889fd02b204dc3d187af0f621f0c50380cf0e5627fa09bc339121a06944fb80cf13fe06ec2f585f30a4e2804072874f13ea280c1b0839d04c204dc11b84190822020a144c61b0381056606d89f302b21e8c3d787b10f8644ec503415993e627e424589f702b227fc0dd850f0bd6149c2998a01140e1d3c17186d31406139c2c48aa113f506ee4ff848b121a0b5c0c38a030e9e28020acc9f90a5a05620c3c48b034a171c1ea86050806169430c83c482b327e424581a501b6168430285c7140203944fa836102b20e7413081bf02ae3e042668f8709c60fbc7c1415993f20c6419e8341037e27bc3e1916713f60ed40ac8f808297036c0d080891fd644e406480cb0a1e17ac2fd85370a562bdc5b78b9517362e5c04786d30f520b8c3a78b9309ce2e642c48aa1172104e60a7813101ce00bc015802d016202cc0d08089001e00340138139030e276c0468171142a052c0dd4137826e002a0a5c0cf02ae0a6c0a541bb84c60694514880303760e743d187af0f62295c89d8a548377200c13183330682295c3d384a90511061e013800d001e02cc058802d005600bc098814f0272069407380db0342061c19c835102e205cc0dd850f0bd617cc2fe85270a6614b43948263073a0da41ad83610e42275c3ee8915147229c452391551392125c53647dd86d20d843908a7701ca23fc4888a41147a1bfc24b4729811a036c0d08a59121e28745108a1b0f521d3c4208a1e8377023c0b981710342022439487dd0f461ebc3d880cf0376075c5328a6714be1cae28d884483771cac3d887ad0e4206ec51c8a7122aa272a0ddc7b10f5a03945208a3d0dfe06ea4ebca3701ca29aa3eec263067206941ce836906b60d843218a770fba075c5348a45146a299438082dd019e297c28d89c914c6166c2df86050922296c2c487958bce1e5445647dd86720694131839d06d20d6c1b0864314ee1f7424582d7019e23fc51c8a6f14e2291c5358a6d0a3645544e448ff81ca28dc3a78a3a8e5305cc04680db0342022452c81d7143a033c50d85110e521e8c3d787b114462884422c6cf0b161eee2f3917f09811ca624582d7143e1d3c3d4864314410d4619c81a50342022448587bb04c61cac4eb83510bd617cc2fe85270a6614b41ce89e313d227841b487a90e061d3c39089e5092f055c11b8fa90703018c89543518e56275c1a889df03ae278c32189e90e061ca41c089e286a31cac4eb84970f461eb43d887b313da27a44f385b906a21c0434b88ff116d125e39589d704c60ce40d2839d06860da41ad89ed13b216e4422864313d21c0406789e10a36125c4e489e50b362b524e4c7a50b021d0c421c5e710861e42422c339034a098c1ce836913da1cac4eb89e30e0e190c39080cf0377055c0dd44978b721e94248849713ba279c2c486970bce22dc421d16911511eee48581a1011229643dd85eb0be6149c299852d13c627a44f087a90e9e2794420c00b026e106411b47bb8916242c0eb89e30c8627a43d480cf13c21d3c4f282d7071221048b889d08e531eb439089ca870327a43d4848b05ae27943a780cf13c10b5e0d289c8830f009c006800f016602c4016802b005e04c40a7813901ce0684044818702e205cc04787bb0e52143c2fe85270a6614b442187dd0e56098c0d28845147229bc53582d70f521b4c3a6818f148e0c641c0484581ca28f451b87a905c61b4c3a784e7147616245538a328fbb29843958a4a8e53098c42287dd0916190c0eb872b0e51270e1d285048e5306943948a3914de1ea43a68a4706660d6c1ce87ad0e4229c438089ca8e53039451e89c30e521eb452087210dfe272e0ab8d828e5306941ce836906b6290451786ff0e5228ec4e4c59b14e5270e17187a906320d041bf8a3f10ae1b443e6884b05191f7613181a50e5628d416b89c30c8629943d4874d148a0ccc1ce87af0fba299a4e1c36906b629a48ba8a44908b28ac0eb8843945a0394513872b86c21caa3ddc08d01b606840448a59141e1eec28785270a6614b450e8a2114361ea417186d30e9e139c50f8589142e1efe0398a528f77122c046817302e20684044864314421ea417181d7143a039450887bf0f761ebc51187dd864e3f823ddc1a50f7618123dfc59b0b42287c3a78a1a8f77145417187a90b82173450f8a250dfe1ca450984bd04d22834191837f10b21e563e788db0e5d1ca617187a90e51075e24585c707aa11c20c3c027001a003c05980b1005a00ac0178131029e04e407381a1011227540c3823104c645dc39589d72296053c0d28131005602c40d0800d000600043d482e30e9a075c4ec809d06661f7c1ce87bf0f5e1fcc4f580e9064e1b4428a818e8e57098c254c1d50491075e17187a9034a1d344ec8333073a1eb43d787b313da27ac4f383510e020c9c34b89cb0f29061e06d81a114b2075c8b28186855f01f44ee4187834a27548ae864313d21ea4245890b04f2278c0c384a9055e1812254c2e30f5216a42e085cd13ca27b437f8355095212f44ec87298636) (ReplayFast.packedGroup 6 0x1a32390c399071e08ba37cc8c910e51bce37c86090de5193e362871c8647185432241758f5a1ecc62387211876120c3d88c490f5e312c3278bb70cba1e8c12c86af118e1f44457885b118a1f3c3fd88c30f9a203c42083231c3a1b4460f87bf14820ba40cf87dd0a3e033c08181751575193e3d687b118921c8419187af18960e641c788030da2307c11787b30f6206f40db864e90071eb43df8a4110821ecc62383230f5e312c70e865b187a200c3d687bf14821c8461d803500f626923dfc7dd0f5a1ec4624886b108a03340658c1f15760b8c3df48458fba1eb43d88c490f5e2114625486b90821f743d687b3188e1ec462483230f5e312c5db865d1c3a211636880cd183d21063d987b10e422102401c7ad0f66311c3d88c490e4230ec28f84830f460ba439888db0f9e1efc0cf87e7157601dc4d2825f01711efe3d687b3188e1ec462487211876147c3d78c4b0f4616943df865b134a01ec61e47dd8f5a1c844aa91570f5e1eb46258c410f66311c3908c3b0646255430085f70fba200c61e48418c2e19123eec65b0752374a390c6010e42009c42083a70f5a1ecc62387dd187a11fc3d78c4b0cb6163c4aa87a307360e6421888830f9a230c357825f134a354406348418e42009c2fe8601080621ac3d687b3188e1ebc62587dd187a196c3908027064618041cd839900c2017c0588d73018e34a459189a502ca023c6a58c3f07aa03f23eec3230f5a255430085f710821eb43d88c490fba2e1417383230f5e312c4aa87a30c0217dc62086cf0a36162c39888d90f9a226c26083a710051f763ee8323108a387431d88710f621ebc35f86ee9123003c1d74871864618042fb83b50892018c435c7ad12aa002a422c3230f5a1ec462487af1896255430085f70d9e3104420c3b510071124400c06300151efe3d787ad18960cb42c987b3188e121c12f81a10f6231243d1839b0e62236446d87cd0f9e203c3f388ad02a602d42f3811502da02240588b2282eb036c3d787ad18961e8c2f7839b0712164c19685e702a60dfc0ba811503262c8a390c7ad0f66311c3d78c4b0e42197432d8bb7187a01ec03e89a51576068412f8593065a1efc3f287cd101e05523eec7ad0f66311c3d78c4b0cb630f432e8bb712aa44fa3dfc07b134a0ee60d083b88e430c8c3d687b118921ecc62387af18961e8c67e83f90f7e1f7446287cf11b620043908c410d9e146c39847218f5a1ec4624832319fa20041fc87b3188e1efc3ee88c50f9e20bc6f487210a4629040228b850c6607aa400c2e705d22e140228a408e430c8c67e83f90f5a1ecc62387bf0fba23143e788db0ff633643d88c490f5e312c3d187310e5e1b443908c1f020a033452047dd8f5a1ecc62387a30c0217bc3578479090e30fc4d280bb08e11efe12e825f170a010c4d2472181b61bec19187ad0bfa17bc1fc8de90a1613a462143b9890e02e2191c615064619643d687b118921ecc62387af18961e8c2fe85f70d121a1c1dc87210bb2177c28d851f0a46310461d8a41076a135c36680cb15760cb43bd88f30f9a01ec46189a504be1aba390c3b90f661ebc19186870cb21eb43d88c4918961e8c2fe85f70bde1c8436686cf0da2310460f84d7019a033c1d38439076a290455d8c3b033e164c19687bf0f9a203c47981510ef204542ba8c450a9e1f0e2a88dfe8f7f1eb43d98c4709061ec462482e9033e1e8c2fe85ef0ff221c446c810307ce1cbc06d84e90df6141c62147218cb21eb43d78c4b0f461c8455d874f833a164c196874d8ef623ec3e9881502a91c863d987af06461a1c34486590f5a1ec46248c470f461c8439888db0f9e231403d89a50e57097c24386ae8e530c9c3bd472185d20b8c52080c9183d169619685930e621dec46c85a191ea23ca29ac6cf0a36162c39884bf897e45f446c44e78022125c1d944a98f621ecc323449790da208c0da44199042105e453886a87730c8c3d689550d96184a1c5c8dd11ed0d463ea8800867b06dc32343238ca218341c7838905060c5c3d6895514150c662c9815485ab1b2418a8282855f015c20542799c3608d46da42379bf6113c71541d78c4a1afc86e41bb894a063e003889511761f020c3c315027d056610b814fa1aa224a0a5c4fd223504e6032800a826f152c251413184d206dc10540e781ce0c8418e8aaa81cf2a941958acc81670ddc0aa40b1871217bc0ca402f805e00ac01680b101660684044800f001a009c0738131029e04dc16a83950272052c4e789f9011a023c4f889fd13ee05644ff81bb0a1e149c2998a01140e03943a789f514060bac4f986d309ce16243df89fa82b3122c1ca81a50b4214b430285c7140203944fa839107060ae4120414b8112052c1c88383048d052e17681390112105c5088a51029602340728a1503ae28720a5c139082e29441768a1105f60bcc1ca82d50342276c4ea89e90f52052c4f0851b0da6063c19189d102b2149c4f184e70b120aba0acc48b121609e416b89e30e9e27920a5c41714a2122c48582ed14220bec1ca81a50b4214b430282790b9a278c4f687210e0e055c1798fa91f160ee48bc81c48273068417a82f905de0bf40a58173011e05645b78b7917361ea43a68139170d056617e82ef05f20bd41ca82d501b614d4065815909160b5c11b83190b8e0f544e1818686332dd45d38ba3174a)) (q (ReplayFast.packedGroup 6 0x31c4dd88c710b22d8c667804514ea0ba4291819f0f5e33443d185fd0bee033c26b8ae9065a225440787cd0ff2040c0708cc307aa129c6578cc908f6054a065c7ad0f6618041cc839b12fe0a7c005805f018e26ec03188c710b22d8c3d88ccf008a29d4291819f0f5e33443d185ef019611ac65785bb011e179c69988ab0d9e1f3412a8cb8907f067c41f48c78f5e1eb43d98cd10b26162c57480cf1971231646e87fa90b31dc43d687b312fe002a42bc85906fd1dc61cd805f0ee11f5e3d687b312fe002c3d987af0f5a0e6c1cc838900be018442b82410162305c5b1808d137601bc03681710d1a1a443eb8db490af1ebc3d687b319a217dc2f7838f0712017c03080631a3a2f8c18b85791a6e31cc3a08cc8905b186432247d78f661eb41cc8389011208cc1208c168de7067c08380b906ef1fec46e87e684ab033c407889515d105d630d864481971eb43d9860107320e6c06389bb0bfa17bc23d8485090232bc63f817108d610ec2014045808a1ecc3d6897f0016017c030806301962ba412a84eb02e909563d787ad0f6633443d88ccf0d9e1b4465c80cd1855079e11c8dbc835b240442741758f5e1eb43d98cd1065a164c1cd80b116c6036c3d88ccf0f4617dc2f78d7f1a66046c0b58cc90af21cec5f187771b7e23c416487d702ea213c16e82b2808b0e641ca838f071201148a240cb8f5e1eb43d98cd10f62032c66740458f661eb44bf800b07361ebc3d687b319a21ec466785ef0712017c0cb8b63008a2ba4065c0cb0de601cc0388cb902e21a345ee86cf02ef198470e40458336017c01387af0f5a1ecc66887b1199e1e8c1cc83890b260cb444a880f0f9a20b442b837717ba01145d482e704aa0dfc1a9834f0692305c0ba8c730482071c13a81e7035a30aa022c7ad0f621ecc6678045007e31fc4dd825702ed0dde3d787ad0f6633442c9819b112a203c3e687e500be009c1cc838900da01d44dd8171090202e41288247182d05de3d987ad0f5e33442c984850f46147c0ce88ab0bce16dc66188570fca0cb42fe8395017202d4013803502ee29d41bf8feb05ba03c40ba4153833a046c2d8837702a51ffe45987fe918736ac11a8df0913b019c005489b81e23faa44ac32d02a91ca6368872886471ecc3d8832290e3179c05a87d1115d21362f387e98ff6237445647d18fa21fa2425c8c1102f240440b438b87162272420c39f0c3e0f1241fc1070fa605523f6c06b00911dc603080b089d7185c27546918f661ebc3d686910ee23342275c7b10f5e13aa3e7c62503851efe6ed842d1c151bce3d887af0196032437947038f621ebc3d68cd30e0633123b8c65f17bd1a463d987ad0cb619845ee41bd8f661ec430085fd080619120b8c7ad0f5e328c0de87bf0f6632740b8865d0e422f320b8c7bf0f621ebc0b880271082387430b84eb8d7e0a7c378441987fa0f02195c3b3051b10640d941738f661ec40fe864682e306f43df87ad12ca0e6c0b981710592002c390806300c2017c18c86910162388c07a86c9019209fa0b8c7ad12ca35440b841738f7e33f40de8d970f5a0e641ca828c82e31ecc3d68c9d0c020e641cd80c71362097c3d184870d5e231c3e888af10b623143e788db0f7e34a466c87b119421ebc65185ef072a0e3c1c48d4b228a065c52e8b4b0a460ba40b981710e62179c3b8837e851b082c6da81e5173d0a263ea87ec837b0a34144832b051a1ec43d981bc8657274c146c1ab0f5a1ec43d78ca30f6632743d1828d18ee120c1118bcd03721912111c2590cba0cac11186af09d620fa146c1ab0f5a1ebc65187b3193a0a3401380431362068412f848701721f943e6883f109630a40db8bcd0cba0cac111484b8f5a0a340228a5d008626c43d88ca10f5e328c3688870851b1eb43d88ca10f5e328c14686d10d9e30a464581b7019e0c66300839b0732021c042805f018d0a360d587b10f5a32843d78ca30c020e6c1cc828d1362031c02f831915b202142c9832d036e30a4171819d22850c663df87ad0f5e328c3d98c9d00ee2f3432e88d11c390a363df87ad0f5e328c3d98c9d051a06dc5e6865d054e3872146c7b30f5a3274243825f034206ac3d88ca10f5e328c3d18c29064e0b8c4388a5d051a212c42687cd0f9e1f9442b8811016a0dfc44a831915b1225604487b10f5e1eb41cd8157019602c43798b4b02d635fa438c7b10f5a328429182e30f5e328c19387b3193a121c12f81a103561e8c2f7839b07120a3442587cd0fca1fe442b80b502060dfc04480db02e2065c5a5486b8c361ecc3d881f30c8d06f60de8646908b0ebc20c81b090831ec43d68ca10f5e328c36886cf1852322c06780cd15b229740ce8593065a055429182e9020e1f4e40788f50ff11efe3d887ad19421ebc65187d30da21efc61447d38f5e1ecc34686590f5a32743d186010bde0e641c486150d0e1944329884115b201dc4d881a104be121c35788cb0fa61fac05a8089048e11bc6028091191121063d687af19461e8c2fb85ef071e0e240ce8593065a1dec47d87d3102a054c08a83170af231640908c9690071f4446347dd80da002a3dfc7ad0f5e328c3d88ca10d9e322c3d980cf15b20cb432c85930f4606740aa88150fa623ec3bc89650c2a1a1c3298a0b0d231cec3d687af194617dc2f7838f07120c5c2bc8c590e82325a346c6910c0e) (q (ReplayFast.packedGroup 6 0x1974643406d8ee21ecc3d78c09169e32b404689b500de01b46428661179d1f7e0b2801b013a001c87a87de8fb700d412b86f28dbb1b7437486128e4f170c3d046d38b92140a356c10f01ad1a46162828306ba03d21a0c3410f0513b624885970c090f0e3078607078513ae3d586ac8833069c0778196882b1bb42cf878085bb1ebc17b86e50e710ace196877884b3186420c41758c3e0f020aac5270b8e122c302413b8bf217a41ae813b032505360d0859102a904a60ce832902a9044e003883d025103fe35e83a5099e12b2071c2e90a46179c3f48102807f00fc02f88c681231ecc3d883ef105900fe01f87af0f5a0e6c3008399012226fc063802707f205d2048c0e30122335402287a3122a196447f890d0e55038e3d787ad13020e6c2f7838901c6282c0ca40e3807e03fc1fc839b0f5a1ebc3008399018e26fc1c48b65011a306c12487af0f5a2d9407f803f0c020e641cd83f9018e26fc0478cb307aa0e542fe80e302260b2407e40e38f5a1ebc3008399073600fc07f83f9018e26fc1f780910bfa17bc1ca838914f209644aa8033175a082c0a9814d032e141c5b280e3011a312c0ea8c1a829b02441ca8399007e03fc1fc87ad0f5e29e4300839b018e26fc1f7825912aa00cc5d6820b038e1ec4669852305d206842f7838901b60b240818c4b01ea1fdc3fd81951202237408a884f10220acc1b68345029a31d40998aea84b31ebc3d687b119a629e429182e9007e03fc1fc860107320e6c06389bf03420f1c2f783890936096406d84fd0296040c66280f70fee065448088a109da16ac665856f08dd09663d687af0c020e641cd803f01fe0fe406389bf0bde0e541c4819716ca02340478c1b19660f5466288f301c2038c6718c4b00660b4c0ea8bac82eb1ec43d9803f0c8a18543d787ad13020f641ed864d008a320c2418cd30a3e0f1c1f4887311921ff443a88b31196217447084eb073617f42f78395071205d40cb8b650336105427d82591a12044c6868a790e4e041a12cc7af0f5a17bc1c4839b032e2d940cd80910f62334c4c080450f460e540fe800b0e420b4c5ef8c4b04b20b741a786af06fe1a441948ca300e62baa20ac0910f5e1eb43d88cd3130201143d186010bfa17bc28386fb0e5e0de4357800b0e421a44651841508dd05d63d887b3007e191430c87af0f5a26041ed84eb0bfa17dc27e895509ae042406987ed001503fe3d787ad007e26041ec87af0f5a260430085ef12ca002a048c175012203fc487803f09d61ebc3d687b119a61ecc1ef886b0c360fbc32381e10fd634cc68e8d21002e003c01e87db10a621b41d886d3053630b23f5c86b0f5e1eb44c0800b0c020e641cd87eb018e26fc1c4877112222d92048c7af0f5a243c300839907361fac06389bf14f200cc5d681f30f5a1ebc300839907361fac06389bf1302002c2f78389049202444b2c06308dd243e3f5803f0f5e1eb43d88cd3073617f41ca8965022629e429182e9121d2596435896507de05d24b2c95509fa255467588f30c623432479c6c311e5255667784eb1a121ebc3d685fd0bee33ec26b84b71975243e02287ad0f5e18041cc839b0fd6031c4df848704be1bca3f5c03f07f205d63d987b102e90b9e36190e2807f0e641c487ad0f5e18041cd803f018e26fc2f78471048e024212ec43b00f3018c040403f807e097403c87ad0f5e25544df81a1004e0b9c45987eb01710b9e3d687af12aa26fc01f825d004e1ec46698831121e071c0fe8bad05ce07aa4aac03f004e1ebc3d687b119a6010c0208bad14f20b9c3d687af12aa328c3d88cd30a462604005806b00da2bac5ef859104f125563d787ad1302177e037800a80f3009c3d787ad0f62334c02285df0bb6121c23f89bf1946010c020807b00f22eb453c8bdf15d60b9c13cc329107d097602287af0f5a097412f8bad008626fa01fc7ad0f5e09e453c87b10f6619340fe803f137e243e30085ef07320e2448742798f5e1eb43d889810f6603fc32681fd0092002c1cc87af0f5a0e24037806d19460c8c120869104f2306a48acd190f5e1eb43908bdf043e34a2488c08d0482306a487c471049202463d787ad1966011460d869b0f5e1eb46598c1b012234c2486c8cb121722cc3f548ff84be121c05a48f38f621eb438d43c389aa0f0a46dc6b911b3185c30948c78f5e1eb44c0800a8e9b164c3a6470389fa03da1f8c3a107e20f02071c7af0f5a1c0c0718cc4912b164c196877b02a223ec40ac8b31029038e0718d5290b31afc309481b8c46184a23dc47b15ce2b3c0938a9888f711ec59b811b18dd203e1d086128faf1afc14f82808fab049c6c347cd8f5e1eb42fb85ef0af215d432886c70eb919963ea881a8c9f187434445358cca1aba23dc12102322d7a18cc309042909561f8804882ef189c1e140cb833a0552038c19f0b262252022c7b30f5a01143d78cd10f62333c0658c2b0da225fc005915115d201c40398bdd0d1a13ac0bb817082a71ec43d682cb0c9d032e3eb87ad0f621ecc667804514ea0ba429187af19a225fc30085f710d60a7c463800b00c2018c0a98cb9019e032c57486150c320cb43908449107e009c18c41538f5e1eb43d98cd10f62333c3d185f70bde1b3c29a8d7f1c0e126c2a685751991032e3d887b30fae19140b980cb07de1eb43008399073625fc14f800b00be) (ReplayFast.packedGroup 6 0x3ebc2a689f30945292e3188a53149618a410f805d1b7636dc80b842d14c62374109848310ee10342a68a611f312376008842d107620cc20b90eb103a0ab41d983af11ba102a531c011085a087c02e82150fd620ec419841721d6207415683b3075e237620681b10cce12cc25a847711ba15040ce4a61885a36dc17f848310ee10343dbc5391169120e1a38011103a218c15681b503620ebc333831b05be093c24187b694bf136488d83db08960f7c877840a949718c45254a5d8f96084a52dc3eb07b11d861f783d88ebf1d84306875e94b318645284a5783ca284a52ac4b121fa1282529c6291fa9292e5258a4d8c5e29324f7c00d13dd292e525805d0c320fbc1ec844b14a2102c43e90fd094212c44ea4a51884a0f02525c4e114962936314902494971364522481990320dfa523c2ff1b2129161f783da948718644ea83c10a4a16743024a418c92191417d8a3f8a521ce251ed101042528ee1cf86190c2528e6008800d1ce128de4318006946b0bfc154828294670a1417f827c90ab215409a4a2f843e06d2516c233042528ae05d804a9193225c875854d21e6128c21284b1119128a626c911b0896103c205854d085a22cc7d34a279076084a512c3610739288e00987c494431f24440840a892b12540634a1f8e92184a50ec2ff0429286e1b18196912310b44484a179c92003c79a4a15853e22ea509c00d036128460f081ae941f153402e89f313b62254506c40f14131364503c44b223528162a683d907b6112c26c8a03881e449444a4a0193be112c1ec83df13ff0ebc4fec86710da4354480c823120127ee2a68895224a43ca4fcc7bd000e435440e89f7842a06d417f88a693e7224c44790d5103a24024f8c3d91126112c43d840e93df00543e249e983be077411881e113d127b61ef89eb88960f624f4c8370425279e16481de93c71b24164828293c30b2416a49df843e0174216801113b6102a4eec867115e19a24edc877110220743e58901836223d610988e783c2239611881da91af0184895481b873e1aec40d48cf896e1282464c627078922ee3648315050122e625090ff07651fbe35d87ee916b01840ab814491670e8450548a7850a0a0244ac54d09491f6e875840e833b200c45540b3833a02ca0cfc4850fb5038e0cf80e28e9b06743a645a58f4e1692445c19d1129088e3d3822290eb067444542b38f4e0aca394c7a90e51218617991208e631ea4398472f8f521cba0a8c19d02a11e463d287908f271e943c9472d8f521cb23bac7a70ee902e60d080b8816b068405a46af8f561aba083c19f020d040e0cf81028203067c0804105833e04123bbc7a70eed1dee3d3877a8ee71e9c3b947798f4e1de2355c7ab0d552126430884890a722cc43a4819916620623e4c8530f91202e429880a9013229c404488591922212441c8f51105228e48088a2900f22ec40348af91ae22e23ecc8e70fb122b647288ce8bcf22d42f348ab915e179a454c8ad0bcd217645585e690b722a42f3437f90ba0dfa3dac85b06fd001e3da80068f931f2400347b98f72001a4ebc39f1aa105e60cd817882f7066c0bd40b7834202da0bec19b02f910662e584188e4f1eb439344158f5e10521a0c7af068105d61cf817491ff068447f472b8f561caa098c2f3026127561cf915693a31ff488840c78352031a1e0c39f0781107e1d1841e832f068c0cb41938346064a35bc7b30d6d0efe1cf83be878b0e7c1e244ab874a12aa46ec7ab21990ef61cf83bc87b70e841ed43d987420f62256c3a5095912be1d284ae88370e8c20d44238746108a20ec3a3083910861d184208f0b1ebc3c247a18f5a1e8239cc7b10e7106460d18190832b068c0ca479f8f5a1e7a3cec7ad0f391e6e3d6879a8f331eb43cc47838f5e1e0a3c0c7af0f011dfe3d7877e84b30e7c12c482f91ba20ba42fc37f0bce2abc42f485589621282185c37f06163fb442a49cf90aa0dfa239c37f10c2217a236c05f0176020a125c4730bda11b2122c245070a092a3efc0530fbd06f60b981bc936b185430b89b51bd1211e4808846939718cc6de487f8c5636f2427c747224621fa3e0c7c1000d1fb63f688730f5e1eb442747e1914e1f82475c8bb11d523be477874693930e3c1c48be3062d26c64dd89b11be1270e3d987af1812197460541e78466079a4ddc45708b237924dac7691be526c62288e048f8726c43e18d6e9363153c2a58d6a934b1ecc3d78045198e1cfc634497f894a259602d818e91431ebc3d688a110e6319c39e8c6492ab196c0b8491580b6154420748a18f5e1eb44508c6292230174868490f8e8e1374252490d82fe03f2479c05d0f5e1eb46068c0b118f1cfc39e9108914332f439f8cbe90e71d0c3a0803e909f1fb4654873f194d20f670d844f1bd11fee3c487d48fdb1ebc3d68c5b18be1cf462e47eb80ba38323eac7ad007e304c3a08bec87372ec434b8bae81630e640448389048e10142fb85ef071e0c5c2bc87d501622f9c62d82390ff502c620285f70bde15e41cd80890162115c3fd8b2f012e2fa23eac4050bee17bc2bc839b011202c43d787ad0fda08e422b87eb181a302c603873f0fa920b65dd873f17ad1ff6351869b00891fee6bd85511c551fb66bd83091c551fae3d987ad16a62d3c34c8b0e8fd33254649865d17891dc60b887b30f5e3214037c6971786))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc23084671485298e24683d894ab0e845228a6307de136443e8a5502ed2b4643d840c95570a7413f40958462120c55780950c6218bc81240958462120c04a8aaf0c6240ec56884830c620e845558ad521e6153477481391f312b561d08aab0c36017443b887d10c643f480b83ab09622bba555c42d1aa23b7a04ac23109062abc5558631090640ec1d08ad5012a43cc2a68ad995b2002a04ac09509622b5402e887710c6405c1d5c3ab07be0f6c523c4d9148d025602e8af315aa102c225809507b20fe41ef805d202e39e4007875895e7186c43b887d10c643f456a8aef87421b24309901715e62bbc8234af38d920a743a8c2810ea21bda578c61b040e0fe43244aef896e0eac575c4a115d30f7c26c83da95b301847cc4ad5885a405a568c4830c4e0e84318805d01221d845228a6307de13642e3887d02ee0f0487e84b10a4a167424484a11b621812555c08915552abe0f981da9557120c31384050ec229141f785c707822a9e244846e94bb29744404aa1801e39824f5c3ef13d5120e31484829203456c0ec470987fa2752241c9010e12120c37d862f1fe2366c6cc865900ba2aac7f1842d15422abc3038aa71cd20fe40fe83d903b62b3e324826713fd2a9e2588d991b3629cc5538f3a955f01746cc8d9b15562a842588a731e763f8c36383a50cb223645578e6907f207f41ec83db03b607742e384a706c21e843b2875b066a167c3c24aaf885a0174553c015001e28da550cd991b3629cc79d8fe313fa2a9c1f9887b07b2123c5508e6903fa012a539c4fd02960f6c2458a729557186452283ef09de0f6455584c709962abc24686490c8a07ec39c4aab93fa12241de4aa1801e00543de4a75885a0eca539c3db0f6e0fdc5304a698f7a1d6443d89ec93fb1b1c25684ab09de2982480c709090618bc10f86c700ba1bec4808a6920b210b400889db21e614e425684b113fa0eca534c62f099a37c46f6805d14d2276c30c86c714ea29ca534c00d13aa0ff47474901843e1b1c02e8a69154212c455589e9159e087c02e842d076629bc480886c959f37546eb84cf0992131453b8aaf07e60f641ed848d08c213f43268ef91ea6078400d8abba1b206c2557ca610c0a13d43db4aab8022003474283f903fa012c0ed81dd018202ec1b082469543087c02e8aa113b62a9e36384ab095a13bc29c840d081e10b42258dd51bae0f641f98a6095431b1c008800d1baa375c74284ab07f207f402584ad09de030c5304a69843e017430c8a4507de13bc5344a9f8ec61d741b28726953700340ea89e894f30cec3c24a7785e21ce2500c3f307b11c26241870914023ffa531c61907de298c1ec4a0180ba087c53b9069085a00443178a01211129de3179089148a0fbc1ec85c70c32385470983c10882290a1e1c3ef078529d625684ab0a4e0fec5304a73895a0ef429c842521e5120e318848294e31864536c3ef0781120e2418fd4949b12c451bca370765292e26484ac908f1b1c26684ab095a0efc27783eb14c1120e5258631149a0174008842d090629b4410448380ba00442168a6f043e00440d8805d0426093c10a8347036a0c6c16f842d1b6e36ec4e78483108e21dc11e840b012a001a537c83b14db105c87583af13db27b42054a6b8c622932525c6311496293237cc6f9115529862ad85650c09292e530821f0e12017453386c709de292c37d861907de29a61ec844b14a218642058877103a0ab433486670ece1a9c324864503c20bec0d78739050a132c37b4a678c6240ea531c44b22620f02530ca45149718c480b4855899612aa3dbc6c7095d1c263148708817b02f403f47098f6e1c24530862f13f621547c44a478942224c447887b10c6102c4f683aa90ab22cc7f84759946e0eba15fc1fb057e0772384c62909c21edc7f88a4b14c2139426c88550f6e017488d83db08960f7c1fc840b10ee218c384870514ce298c2a68a4713c60b243ac87551889299e02e84d92236112c205887710c60f6c1fc83df11663e044488e5694c73cd44488e4894c318a43db8855085a3f8a42ac62910a9283e18a88b493ff123435b49f3881e237689284a290ab01743db885507de28144598f8890ab18bc7f847b78c52292c10f885511ba18bc4ff8a0f00ba276c4f9889520b237bc6f58faf085a298c20682ff0f6d294e0fb81da941f004482c49ff9496215446e821f00ba0e845078a6113b6102c22583d907be27fc4fd8a5294c301740088a60941f292c1d08855043e01742168a0f14c30e840068e8514160fe45028fa694b3004c75949c5828206944e24a478742291a501c7390c99236635d88d893bf153450148dd89ca13844ef821f00ba41647ae8def1bd62374109823113cd277e52c84d9043e017488d83db08960fe44ef840b13b600347424a5989c2136410f842d20b20e841ed83f91d0a0034507ca0f14a7282c7d347e18fc220ea523c6c90592184c31d81dc90ab292c5298a47073e18bc42a89fb14b1215630c805d07de0f64225840b10fa43f442a4a47843e139427084d9148a3d741cf8a4714b3282c7d74a4780ba1534879888113b6278c3e58a4694a7292c10f8a53084a096430c821f0c5e2964747800d078a12c45304a65831e1282530c05d14c129661f78a5894c327cc2504a53884a096430c839f00ba13642708a451d1e00341e28a0b0962) (ReplayFast.packedGroup 6 0x2e460588de91ba60f8c67e48018c1620025c6c22f00fd079e30083990712091c2f7846f03ce2e2e34a89c283cf1804058842507320e2412385ef08de0e3c1cd822f14ba21ac0f34b899c4e0b9c70a4b878cc2084a5bdc6c90f5e1eb42fb85ef16f5281602d8a04970b079c6984b7981620e641ca838f0712388c10f8da093771bec3c848e99c1e10b46ef46658cca179a3eac4d90949151600883b289531ebc3d6875b0eba14e417f910c88ff1f54715432383e20702058c0b107be0c8a058c47f01620e641c489d7048d11fe05883990712185423f81bd048511fe5c284250f621ecc30a864701622de40ea886b0c8a0fe42a287af0f5a11fc6e68d8b19de017400689e904321a24306871d095111fe3d887b30c2a191c0588b7903aa21ac32283f903c215143d787ad17120864344860d0ca21c7423f8011075e219c86a887b137623a45c34b898a8a02c411888451b26339c02e800f04260ebc4318832908b00444224b858f621ecc30a864701622de40ea886b03c21ebc3d6868d0d0e0864306871d095215145c28b879c1618a47024b85816208c402e821310662074878847e895312a46ed4a5d80ba29725bfc01121dd2dee3ae875b062a15d252eca5d08152de688780b096e70ebc8728b7c91d302c411887b30f5e01741098217043221cc474868c96df1f1c10b447f88fe366a5b6c497075d23ae0f0821921e120e6475883893772dbc71540b18c2a02c228fc1531b6512a63148dd688ff18a46cf40b18162194c3d987af0a3d02c6058865116da26ec1d0913481632dcc23f80b113761ecc3d88399072a1854254864507f2082c0ef8629059638ca5b9c47f01622db44dd83a10c42184c32887d58c5a21ac6e2447f81622dec5b689bb07421ebc3d68e051c56375c328875d05fe11fc6cd86210c2511fe02e847f0faa086488582148fab1ecc3d786150d111f0e02e90f110422dfc40f447f83c211fa058c6010bde02c45b9846e81631cec3e18e0516e634c43ea80b096e7272c4dd48c780ba231a3e6d0eb08191f0e4dd88b30f861cec3d987af071e0e2418b87cd114221cc39e8c710d322faa450c7af134a1a645b98be88fdb168442e47c38e760e241c787c3062e1f5645989ba8f872db414189bb074218042fe85ef170a2de416487d50a0e446c23781390bee1cec2f785730bfa141c45087ad0f8631bc1848d831ade139469d47d593760e8430085ef08ce1f343ea87fd0fda35442374b79970a1cec4dd86010bee17bc1ca838905a62de411a87d50af215cc0a582ad08dd2e1639d89bb0bee17bc5c24b738d322dca3edc7db10752e1617385730d2a1f525c1c54b09492e0634b8c1496ff43ac86a840f10e608525bec05d08151a5634f869500892dee04889ba96f318a46e14b778c5a370a5bacbe916e71cfc6084b7187be19125b7c6291c652db63d987af0c121834344868713760e8489f49cb874235424ddc9bb1be2272c4dd854516da26c4698861513ae06f25b6c9bb0c2a06f42a28e050f6618042f784690f5e111434383c513ae19445b64b6788ae113c69248f3847208d468e48c3918623cc6fd49bb8c5a26ec3158daa93772d9c3d986150c0217bc2a284690f5e06f42228687078a19444eb8b6f1a4a37ec4dd823911e52dbe30085ef08d2113c5b6c8d70bde0e3c1c48b39062e1fb45b5c0b11a6d2d9e2a28b538c5637921cdc7b30f5a0e6a5a5c1f103b52d1634b8c0087372d0c1cd8bb496871ff43d987ad179e1a645e94b3f8ca6018c21f841e8a8b194c3d987af0c2a147e21f86868a37194c20f447f8c2a12a2218c58f0f461cf42a2804508fe10c445880110a3e146c1d84b3d84be121c59dc8cb0d5d2ce62ca8578841f1b241074b238c0e0fdc1ed85290c892c6e1ce82b903f60772586c2670d6d2c0e122824704c6077257fc52d0a4a0f5a57cc5cd08d12bbe314809495b31ddc2d08a4e94db13942504a51885a0ecc20684b10a7212b2512c7c704290256318809509062bbc2028a6d14a2289414d8ad895e307cc0ee40958906025417f8af095ef0e946a84af18d8e083a577c62f0c622bda56cc61b00ba07140e1821903e6081c10a8aef1cf1289630d8dd7202e07cc0e08a25038529b630d8761148a0fbc2e383c10912275c2374a518c3610942168a5103e621ac0e081c314da2892528c42d202e0fbc5284a798c36184a533c5710f6d28a6224808683df07bc15c81dc88cf0e9450542ad874a04e2095c7c1100e04aa04ac483012a28a41568a6688c30cdc130839c855b186c0f984671c2a384c317908908c241a4216805d042620cc53782ad001e199c53c8e9e88c32abc0f981dd06c2186c23081c104c2091a53cc6a715e1297e3b2875d0b3229e252acd6f1ada0e72514c0950c6218bc2418a5500ba2bdc1d08a2903e6081c80b8e79085a003c52f89fb15b128a61d08a550c36017425481c103860864109883b106643ac44b82ad14522254512842d0cce29bc353800f15e2282c72e4a25866e375480b8aaf03ba09845124a5580ba29543178af78c3637b46f8902503e62abc0e081c303ba098419b8a2585d62892579c53921e5291e3e3821287570eac433887b0816112c523911a800f001c4318a7495df003c5374ad584da1ada2aac7f10e610aae155855494871dbc2c2885e88cf08640e0427d855209f2230c761148a)) (q (ReplayFast.packedGroup 6 0x1914021820a8cbf05cc3b886010bde11ac32f81c707320e2412080b10f661ebc3f486331812302c6f4865d110d197e3b88b67136234c2214c17317c60936032806f0f661ec430085fd0c8e1914103912b080505ce30085ef08d205cc43f8daa837b00344f44173871e0e64058886b045e01bc0b987b30f62191c3b8805d037a20f4126865f089e087c67a8a9b073509360de80b10ee220f403787b30f6205cc435805d0c8e07846f88d051b36006410f800d157506f603787b30f6205cc4358771071e0e64058822f0c8e07843d781bd1a0a386c6cd821f001a2f3c5e881b10cb61bfa0dec77101622e4c03781bd074e21ac0b987b10f66191c0f0824d103e18ac67a8d8d043e284a126c05d071e0e64058822f0f5e1eb486a887b16fa103c2148539049a0bfc439875f16f22d0c109424d842e085412689d1043e458a463c7b30f5e302c443ca5d0cb630223f4c8f317091dc670287710c52054c70547718ee236ba3e1cc6d02322b923b8c62d1c091b3e10f89f88a3f13f425744a98aa20c244884431816223a471143b78f661ebc3f4406f876e18ec03740a1859203d2037c61b016220040378e011b26087c70283b703c2186430b8dcd1c0e43c4410889701420f6c26c86291c160b9c467851e814320045a98e0480df0edc0f08801016218042fb86190c2e186c22480a100de0e3c1cc80b1045e1ec43d78e251b36375c216821f17961b3c5e4406f8c360e3c1cc80b1045e028430088010bee18642248431085a01bc25483d88dff2df487588208953180440085ef08de017c5cb406f82e21ecc3d786010bde11a43b8806f13aa197a218c61b071e0e64058822f0142180440085f70c32112430b83950712456410f86ff086218ac6e44431974e0e541c783990712456410f8dd90f661ebc5d5876917a62edc6ef40a1876e10c40588e1b0c2e186440087af0c0217bc1cc8389014212a42348c7913a22e445c081fd048512a601f80b11ba6387440087af0bfa17dc2f78bbd1c461e2470f82e709ae38442b984b70a9632d2218c0b108960f6441e40a1900202c470d83b703c2186c30085f70c32112430b8e1d1ba62dec6cb89550d2a02c470d88c7084e01740088cd9076e078430486070952388c3e1821b0d5e232c485888701421b440d98821082e43ac218840e81431ec43d683990712306465882470112028447f89bc918f182430380b10d321a5c46388e496f702c470d804501621a7434a8bbd118e388a4aac7b30f621ebc0b8869319361b3c64c48e58952388a367c0110da21b3c19546ff82e21ecc3498bc68777153425143b791ca2f0401f8693178225541dd86090f661ec43d787ad195a0edc5d8871a876f1ebc3d98bc112aa32b41dd8b7b0f661ebc1db8c9b0c321ebc3d887b3199a00fc40087bf0c9a1bfc1ea8cc0876f200405886010bee0eda5e0c95507762dec47288010c1202c43d987b10c0217dc30c84491782185c3268bc3008a2f345e98c99190a0f5464686ff1c5e1da45de8e3297a7200431487be979b1ecc3d887ad0bfa17dc38d82e707aa135c6558c85194a10b43678dd89787180440085f70162112432d869302e12f061dd8b7b10022f045db8e0f0ed2185c7034bc191ca20043148e0a977f016c2074bbd8c0e182434a84a892ab18644aa49d5843e2f1a4dac011075d255630088010bee02c42248b7b11ca27544aa89b493ab1a7401f49558d2e25524dac69d00890eee5bd861b1002239430486070f5e1eb44da875b0eba14e417f83bb0ffa197c10f8211107643ac5a990f30d3a2e9a32fcd93089e36321ddc61b071e0e64058822f100218042f7846916f61ecc3d785f707762f44656865f076e321a1ddc61b071e0e64058822f100218042f7846916f623942fb89d50c360e3c1cc80b1045e200430085ef08d22dec47287b30bee2f3c32d83ba936b20044728b530c360e3c1cc80b1045e2dec47287b30f5e2ef422782371b1a087c4da803f0d2e2f6a5dec61b071e0e64058822f100218042f7846916f623942fb8bbd168627444eac66107771dc41dbc449076e0eec4ea4bbd8c360e3c1cc80b1045e200430085ef08d22dec3d987af177a2de45e88bcf0cb629725dec8010c0217bc2348b7b0c3623941c78399016208bc3158d8d0f5e18ac4da821f17a12dee05888e5172602c430d8d9711ca2e7405888011c0218243d987b10f5a1c6c17384d91c222dec711854b094a223c43186190c2e19346e98e1d07be00445dcc4b707612dee400860716f52ede303880105ce2dea158c05d056243ca5dac06102ae0212472c6191bae1ecc3d8864d07be186c6cd8011100238140588e1b085a0ebc43490fd10ce435430b8e250c0217dc2248609176a13645db8bb91be218cc02e821f1b7a23941094bb98df6233c5c44bb78c321ecc3d88601100217dc05884491c0a386c6eb842d02e2186c3d78399071e389c37e8c9f193219741178bc8976b05c43d887ad0e36389c37e8705191d2ec61ea864c975f02c470d409b80aa026a5c0c03f0f661ebc5c08c0a975b055c06c451f8c5a147a5d5c69317b52ea60318420974f011432d803e974b059400d8053025e4584075490f8f12243a5d1c15317392e860ab8140973f20748734b9d8c52387a3f0c7e101392e6e10f884497331cf459b4b978c16002a5cac0630876107a5c9c62b1bd1) (ReplayFast.packedGroup 6 0xf44234389807a29ca19ec03d13890b5e01e89fc851b00f45304223807a13b20aac03d02a9079e01e8a3083af00f416b41bd807a21820b9c03d097905c601e860482a700f41ce40b1843e06f204ac7c316b9024608d8acc80df2fac5f6873d17d101b60349090808b0cf4117404380220a341d8403d807a00fe0319090807b010c01f803d0862011401e803f008601bc3d987b107320e54323864507f211fc1054045808a00fc01e82231bbe21ac5bc803f007a01bc3d987b10c8e21ac0f088451b45011603787b30f622dc201fc0430742002c02f80430742002c0228091007e18042f78399071211bc123809517c601b40a987d50d321a5c5fe865b17010256459804280db02441cc8389048e0114058838f17c60254117806d02a7279c6de406d871217bc1cc82470c0211bc01f87d50d3a01b421440958bee010c04886010bde11bc0a585752236140401f80450ee205cc1db854d02a5011602186010bee02c40224091812a00fc3b88d4d012205c40eb81e71a21024604a803f00861dc421680911a7d05c604a81711a9a1dc430085ef07320e2402f8d1108de091c22b823917f914f62de83571085079e22b81e68a2b12dc45c4095812a05c2218c09108610e6e56b8b470232315a0a9c771007e2bbc70b413194fa2c140908b00812b017c0308771007e010c1cd8153026202520a9c39b17c6010c30085ef08de446c26c80db0ee21ec43d787ad0bfa17dc24d85750a0e1d7c360871d05fe0aa40a98d5f1a3a15345d2439b8c0217bc237803d16d61dc2098c06117c6017c1cc8389048e18042f7846f026200fc3b880b107360864390869d085201b434c88c6885321ac68e439b87320e2412386010bde11bc01f8043016217dc1cd8515008a10a228ac3990712091c30085ef08de2e2c01f44298ffa2ecc2144095812a2e22214c7b30ffa2d121dbc3990712091c30085ef08de00fc3b88d151af6115c11c89c307350b9e047808d14b908de05d80488447024402141d7816218042fb89d7089105c62ee804282b3054447f87d1102504c602186010bee02c401f87d5008b0244224403f816200fc70f86291c3500fe3d687af007a02c4711803f0bee010c17385ef0ebe22cc2ba403f8162010c1738e11007a388c360877100ba1ec43d6871b09b2386c01f80911ba500fe17f803f09421a540ac403f80de02c43d887af096212dc3778e1c807b010c3b880b10f6618042fb85ef0e760244224803d076e00fc0b887891c3e0b9c2b987e91c2100fe0588043076e00f439d85f70bde00fc0228572807f1dc402180b1076e00f401f854b1c2201161738b9c807f02c41db803d17461dc4021809101620edc6e98427007a01bc3d987b10c8a0fe4323873b0f5a0e641ca820b035610a470f8789008a00fc11181d717b21bfc09886cb046e0a02214c3b700860b9c0eb86fe876f00f430085f70162010c048844907321cec3b885ef07121f543c483b70a2a1efc17385730cbe152c1218429114114561db803d0c0217dc0588043012211243ea87890e7617bc28a87fb0ae60b9c5bb4515876e00f430085f70162010c04884490faa1e343c5806f0f661ec432287710f5e1e8c1cc83890a7a154439e8c9b193e1a6435486971806321c12480a507aa02245a48c91033605ec28a86648ff71f543d983990712324c34c824317fd0ede01e86010bee02c4021809108921f543c487b30e761dc42f7886b076e367c6c582e7085a15cc6ca87e98a961a4c64947d5974e05c21dbc86b0c0217dc05880430122112403787b30f6219141ef864703c21cec2f78399071e0edc11781730ae60b9c3df8b9b1bb505ce3d987af02e62f145eb865b17a90ede01e86010bee02c4021809108921ecc3b887af0a961f54173865f076d1f5601e86010bee02c4021809108921ecc3d787bf076f05c439e8693193505ce10c87b30f5e303c1db403d8c0217dc05880430122112403787b30f6219141ef864703c21cec3b885ef175e00f40b987d5085a366c5c488450936152c10c8573076d1f5602180911bad05ce02180911bae1ec40218baf0c0217dc058809108921dc43d7842d02e205cc30085f70162010c04884490ee22ebc21681710f621ecc03786470c8a00f41ef81e11b36211432e86fd193100f63b88043012201bc3d987b10c8a0fe432381e107be18042fb80b108922ebc43581d70f661ec43d78e251bae34146de8769085a003c00b88911936327c43287d9007a00ec31882e90a46121c12f872f09d6200c46f46ff8ee202c4708854b0bee1cec2f78573008602446e987af0f5a17f470e84d7096e32dc65a873f0852318232fc0b11c2210b46e8442980860e841c7838914160c5a126c40f08961f5488d4237871e0e24233831682e71bf464f40438cbe10a402181730ee217dc2f7824d139215e411b82310c661bfa3e6c309042d1bfe05887af1bd237ec6b3805d061215446368217134a20ec32d87cc846f17dc02185ef0cbe10a4126857902e62724300806f0f661ec432285fd0c8e081c20181c70ee202c437f84690cae28ec36282370c66230a11bc7fd046e1fec6fb46ff9a8e05ca214c38f073202c41178173038e01bc3d987b10c0217dc1ca86470c8a082c1fe844908d9010e32f842902e62f8c03281c70c0217bc1cc838908d2090c055806f0f661ec41cc83950c8e))) (q (q (ReplayFast.packedGroup 6 0x2f4c5ae82b30eee1b4432e8b1d02622f9e0db822e97c700d40834bdd83461eac3d48b590c7e2d6a1d6c1a3008a04643018397075a1eac572c6b716b10eb602281a3023227940d489930052047401587c910da00d45a0828512720c7c41685ff0332069430185f906fe20540a6839b094a2d541d683b51bba112431d86550c26236436384d6894b06940d384b101a90ad627184a4808b06941c685f9034e0ad45728785008a2b8e37286e301a91186019825b08c2041a022c1a5056a2b944f28ae305d2148c0224ad58dfa1e42022c1a515c61ea42fc838d0f0a1b340d18a91069206a44c781990c060e5c30b87310d6e238c570825f08e60c7418d8aa9008a2aca3b6c5f1070e1d2c46d87a0856b068c0d28a91069206a44c789e50c060c8415a8ae305d2148c3b68ad50ece1d7c29182e90f4e17c40cc838708e6238c39786fb0f411db60d281a3105a17c41c38e2117ba1e7423d81a3034a2a442de87a70352263c0cc8be115c2097c243847310be238c3b6873097c3180c1cb86b697bb1e9c0d281a9131e066430186fb0e5e238c2398ad584ae097c5548ad515c10ad63b389e5056a1d7c5ee4bdf8dce2b725eec82d034a06a44c789cf1a1e00d40198ad30c862a8a4e7c1a9034e273c3218046939f06a40d38048856b17c41c387a106421e9c0d181a515220d240d4898f13ca066430183970df61c4c55c80df05b61adc570825f139e06b415a482d8be20e1c39d879f10592f6e0d481a31322097c5984bd983460694599811b159502460d181a50121271e0d181a5034e271c08d89d897af2b8c08c8b5a97a704642c98b5c93cb068c0d281a713ca04644e647958f520ba42918794905b17e41c6873b0f0606a40d181a50c0611ec5e88bcf13522f4c5eb825704be20b456a8c6897af069456385f9071a1cec3c18c6d0b260cb40d18b2f0b7a0d5c0d38a49035226a43d2819917ae11cc48288b717b231a437e8c6b0c7a3144242852110bd2f660cc8473119a06a455d89a897af068c59785bd034e29240d489a90f4a066417282e9171e31ac31f8c69090e190c2758c51119614844584bd38346069423d85f9071a1cec3c18bd1179e180c1cb86b70d2631a240cc0df05b620640be4bd1834606943a1873f01292f3e0d181a50e7a02460488b34971b0e5c1c681a503522e325e6c3d922360f7c26c89b097970c341404a2d80aa28b25e4c0530f912f1e02c87c893bf016c4ef4bc587b6122c88d4bc3842a2f0688081b4977b1b0432887648fc31f8410b4bb788421224211400780ba001a5d9c6510d761df43b143af801e0eba5d8c01308ae43da5d7c881081d1f4e14082eb05051f3e1ac81c50fa61f3a387c4890d8e0edc36387b70e1e12b25d5c4fb223505de1cf817689bb128c26e8744974f146c2e08420974b0fbc30c86489747180c2fc8449173b06a40d28080921f139448748598c2e21625cdcb9b1bea18c46d44b9b8c6618bc6e04b9380061e8a5c8c1a9034602a2232c1a9034611940544b8b9b0218a46bb4b899b8e18ac6ea4b859aca0f8c6724b8180ba01546934b7d8c5a34b2381c1a3034e1c0a5bdc05d00b235a25bcc7330de12dde0a88179102e20325b6c01116d92dc66b2862f1b011186462885686db0db41b7846101952dae196877696cf037c6704b538d7e09fa5a4c7550f3d2d1617982eb03b92d0e11581c496370a6c4e94b058a9e1292580c3f907b11fa600f84510fd21ef256cc00904de098c0554abb84be121c275450d87420e8c246846886ef0ba4291810506ee02da284c50d0bd6142254dc3a507420e8c2e3846b0bf6140a539c427085622a22d1c39f0746168c3be84488e5b0ba43964a618ba2065a518c01d002639ca509c6cb14620a0c899835d032a13e45094a318d960d8c07981951427171425749fd8a9e128a4eac60d13a3077c0ee827f05060d6c13182f30532054a4e4c52d0a4a0f6a4e2c57b0af2170427a911a938717a42fa846e937b08941148152936312844d2d0ff0761255619d8414922319548a048f389c61282474c1dd06c20bac1ca48e58c4e070a46fc77f0f0a17a42cc87a10ec9231e1b2879e8f4712dc3d148c38ebe1d9435d8784844716fc11148b98a9627ca450c7ed0eed080e10181c29123149428548878b960652405c80b110121ce0f8887290ff16740b8487383820cdc0e1486b8b9a1e7a1d7c3e3075d21962e687a08ffb152c3fe48618b82171c257484789c2277a421c56d0f6d149e0fe81da8447149c111483d88ae103a3fec40f0ff7449425247e990f60aba3eac43707da05c23e9c2ed0f6503ce1b180f30b96065a3dfc457081e44bc04e47b384d20cc40a947b18352069c3d840a18346069c05047b183e2011a3d7c1a5034e447a3d1c7a307651eb602a87c88f4743fc2514771834a069c06947218d9612aa387c5250dff171c0b846a98ada108234ec6c905011a562168b7c8ccb29dc38791368cbf1c5453b4605866e180619882808bc717642f085e30e7e0d2c56c45fd8b2616844138779061205422fbc2e30da21cb228dc4390a3517be31d861289db23643c244bd82be034223fc501223511863e98102886315b436384ac885311141e043b78b2e167425640c7810a020413580c6873b17cc0b0839989920b0606c80d305ea3faa0fdc1fb0582077201ec03d16350e5601e8460871f) (ReplayFast.packedGroup 6 0x4844c38be11526121c3d581a71382066407d86e50dda2a5454682e90a4616042aa88a881f703540d2804500e2049c0d481a30242261c5f08a9304be1eac0d389c1105a06641cb838715020c6c17080fb08f60d2c1bf8473121624143c9869914fe091c04488fe81f706940d185f9071a1e0c35d81a9130e121c48b81a7138217c40cc83870f421d2c37d86130dba1b845468a950b021e5206ac04500e2049c0d281a30242245c0d385f1071a17e41c385ab0b5e151c2a185ad151e11ec54587a10f3e1c5c0ea86550c261d8c3c286e90dd60352038c1a90346180c1cb80fb132201c424386b7166101c630183970d6e01144e3807117b2148c0cc81a3034a03ec5428587069e0dc423d85af1162232c0d4899116621a4c55d4371808a271c0388bd90346069407d8a850b0e17c40cc838706e21e8437d879487730d440834371808a01c45ec81a3034a03ec5428587138e16ac2a385430b5a2cb45948523034624bc2f8838d0bf20e1c3d0879f0df61c5c0ea86550ec6184c3c286cd0dd21cb425f8b2a83ab17c4301846909f637f208fc8db0f0a1d8a038c34f034603ec02281a5023e075403885ab0b5e2cb4572847a869f068c07d892f105a06941c685f90f4a1e9c66e847b0da22cd20eac1a301f6069402289c70a2e14845968b2515ca11ec31e8bdb03462cc408f81a913220e5c1c3864315ea00cc17280b90fce242c41788cb03d613ac0e3869904862c2a08fc1a30352264408ec487090a2cc431e8b2480e301140d181a501f62a142c38199116221742f388fb104e45f41a880450346069407d8a85023e161c4e3882d071a17e408e86cd0f0a01c4048411d834606a44c881a5150a0e342fc8b6b166a1e1437186e516562c64170832517c62fa207dc045034a0e342fc81a7023a1e1407d8ae317b103ee0d2804502362f842d881a301f611ec3d285f9071a04743c286cd0f06230c32a89c705d2148c3038725035206944c58ac9090e066430185f90c8a1cc447088b10b06160455f90df158504760d481a5008a046c4c58be11592121c12f81a301f611ec3d2811d0b62271c416819901221d7c2c28e2103aa2f64174852310be22c43b788e10e6107560d481a51316273c687803500662af43218a9c81f70694022811b0c060e5c07d86b7159103ee08e8045023617c40d283870f421e7c37d80fb17b20d3c2c28acd0e9607521a7c045138e06a40d2811b1316121c2d881990f2903ee2f883870f4206a40d2811b1316121c12f87ab0b62271c0d18199071a17e40d3871315ca2ad407d8ac501be0b6c6a485170e661e146a78a43012107560d2891d071a17e42c28581159a2b0c36e8784823b06a40d280450236262c4e381a306e20d5c0b5816706a60d3c23d8aad156a2f843898ac917b2121c1bb803303aa2a72022c0450c060e5c08e86b718d104760d3804514920474635852305d20ee40d28ac7035226a40d18b2f03320e342fc839704be121c07187c30f061e14276816f064a0ca46108bbb0de600cc5f38b8e89db255c0d18b2f034a0d5c3b6847a82df097c1bf890b0ffe23fc0b2810281c7097c29182e9065a038c0b7816906fe1ffc08140e3865a164c243825f0a460ba442f816701c504761dc8045034e29240d28ac7035226a40d18b2f105a17fc1c98199071a17e444f811d05ca0b6c1708b8f1862308431f871318d211ec24385bd09da1e1439c86430f861bec62885930a4214f2276c1a71492069456381a3165e066436686e70dca31843e1858d0a3a22821dcc04512ae068c597882d034a0e342fc87a50f4e337423d87c30e9613b208ec04517ba227c08e81a7149206a44d4819906fe242c4818c5116b62e3c019863d077231a25adc04517ba227c08e8b5a97bb068c59781a506ae0d3c23d87131861227e0d28045158e068c597838d0bf20c941968c21113e1f0a5adc1a7149206a44d4819906fe240c3218c5092071ffc2908be2823b06a44d4825b04be2e3c31f8c68808b20b40d481a3033206944f2804502320c7c4c9811d0baa17842ec851d0a2e14842918b5516ae2d045ad890315ca11ec1d68b1108e6096c12f8afd0c822d62588c1a305ca190c57e43ad8bfe0e4c0d1890511fa1e4437d87390d9a1b8c1d64ae58be20e1c38887a09207068c0d2834506962c84230c71308f504760d18045023206a44c989e5023a2bf4019825b05ca2f845ac84870de50dbe1728460823b068c02281190352264c4f2882d033206941c685f917ba04741b782db05d20b845908b5b163a18fc5ac84870e2611ec3c786fb0e2a2d5c2da8791120622c45e9889f8dca1e123c7c1a3034a0464389847b0352264c243831f0bfe066416e8a7717a62d743af86cd1c621ddc47c88fb100622c43c78aba8e2717c41c387130f4104760228119034604741a3834516222c840eac1d5072e0e1c12146d18eda1e1208ec045023206a40d189930c060e5c08e825f15c90476022811917ba06a40d18993063e27940cc8857118a2f8c5a0811d0c862d6a1d6c77716b90476022811903460eb458e89e50352264c0cc8bdd063e215c462837f17c62d043208b59102a11cc44f88fd023a0e342fc86d10f0a1b343768b550b1a2fa21d6c199008a04645ee831f10ae23144f283ad020d2fa6083814d098200a401587588da3011418f8119105a068c0d2838d072e)) (q (ReplayFast.packedGroup 6 0x56410c81a90346050c0228d7100fe01440318d69010e109420588791a86017c6898221011601c40d389b3134e26344c285b1069208342c38151101a026c40b80dd02f108460d181a5028601140ac8219035201fc02f8d1300c635a422b8d7682f705ec3a0873d135905ee4d58743137d05de30185f907460e7c224415982ee0e341cb815882ef022c02281a3034a050c03881a9010e266c4ce8989084a0d242d881770b0e0c7c0a8873b101a205c451817b0aae12fc6bb417783520e342fc87831b0a1d044cf408b811610940d481a5071a0e5c04381598f5e08ba045c1a3034a050c0228d7100e206a430185f90116086410f8d55010e01fc028805f00c6344c6b48449223a023c0e0840b10fa43f40f98393071a0e5c1c38d5b0c66359431883ef148a36040bb84d909f612c42508a54811701140d181a5028601c40d4808b1ad20b9c27640d581aa084a045c543034606940a180451ae201c40d4865b00ea09746b0865d19ca003c04585b10c8e101404485f708ca35941d7886721aa22bc10886690cce178c47f82891149022e02281a3034a050c32e8ce51ae206a432d825d1ac2150c03a80710bfe180c0458d1308ca35945c28403075e2b4c43388af0cd2199c2c98159063e3142045c00f011519761cb838d0cb608bc0d481a7040e011a32dc1a9034a018c03f46479a26022e04680550116291a2fbc0670352068c06a45e38b0a1d042ab45a3840e07022a1c045034606940a18071173a017c0318d1305ce35a229ec5f1070e1e7a209c6170e6619121e1c6170e66191a1a2cd5b03ab0b2c0ef411f8ff61032051c6291b0101c61a280a300e2047c1d185f9071a1b4208fc07101460d140ea81a3034a050c02287490e9617e41c687850d4e35c42f881a9034a180c1c387a10c2e1ccc32283c3023e086410f8d550fde168c04343c39ad235c42168a3b1ac1047e6bb8d690c0612fc689805f17222e8c1f78af880e301c408f831f01460d140ea81a3034a050c0228d710be206a41c38d770f421b043b186551ad20f0c209865b097e13b6689805f1722112c06a8a5c897f115c11c8a5c882717c40d481a30c062d744ca858702b2022422b846f16a10f0e18f81a903460e5c1c3865d041a2d744ca8b150b0e13b208fc07103462cbc2c381a9132224bc051834503aa06940a180451ae217c41c38d770f42047c32a874b1ad22cd4196865b0cba1fac22b8158823f1b041c685f9023d028e1a281d5008a068c0d28143071a17e4461875f1aee19541e18b370d32028c58543c3834606940a1804503aa35dc03881a9072e0e1c18f84130b0e0f0c4cb84bf09db091c0448158897f068c1c68397162e08d41068d5b160e2abc11743c38d2635da051c397070e091c07d8397070e091c2fc838d0f0a17c4301846901460f0c5d144139aee068c3498b5e868b01140d181a5028617c41c38d85068a1e7c1b8c3710e821cfc5af437197322cba1a2c1a3034a050c0228d850bf20e343c185f1070e2d7459a87430f3e2d920eac045034606940a1838d0c0617e41cb81d50f06361435b8b3116b21d045b041d5834606940a180451ae20e1c0ea83710f0e104c1188be1169e21946bb83450d821d9c3528763117a22fc32a90eb0f962dec6b48b870815104e1b881d5034617c40d48603072e0e1c35b87a1169e1b041a287670ec61954209846e86e3075402281a3034a050c2f881a9071a180c2fc839711861d7c35b86550ece2d3c5bd846f06e2104e02f80a686e335a46b881a9034a028c1b8842501010dc62058e2d10ed075602281a3034a050c3018397070e112c0ea83450d6e35dc5b186a3162603ec12343458c060e5c35b81a3071a17e449d86d116c107562258045034606940a185f1070e1d9c3af8d770f421b043b186551ad2115c68980fb80be2e42038c1a3034a180c1cb80710d6e2a4a038c1a3034a2a445428143008a35c42f883871aee01c454b87410cb619746c28a8914fa1d7c3d086c10ec619546b4807501f6112c22b8b911a2503ee2f881a9034606943018a8b14ba11bc06ac231014d01c60d181a5028601146bb8917071a17e43c187850eda1a4c54c404581aa06940228071024e06a40d18121130e2f84549848704be1eac48b81a7138220b42ff8393071a180c2fc80fb0f0a2a5c2c2832103aa11ec3af834b1c4238a432d869715122a2c1a2851d0a2e14842918a8d151e2a1c54a83b50e7218dc386841308910d160d181a7034a27042ff819910b6217c8b482db05d21e445418a950df629da0eac1a5008a01c409381a30242075454085f9071a1e1454b83210b0a03540d4898717c22a4c243825f0f56069c4e0882d03320e5c1a7885d115616843e887790cba04c411781b7017200cc53d41d580e2068c0228127024206942fc838d0f0a2a5c190858501aa06a44c38be11526121c12f87ab034e27042f88199070e0b840ea87a10df60d3c454885f0fe20d142fb8a830e262a521a7c1a50346069c4e085170a462a3c5728a9483ab011403881270346069409085f9071a1e145f08a93105a11ec3af86931c5103ee06a81a5008a01c409381a9034604844c38be11526121c12f87ab034e270441681990d9a03ec54b858506421ddc47d88b10a3a145c2918a8d151e2a543738ae5150211ec17085e281f71b3406a81a5008a01c409381a90346) (q (ReplayFast.packedGroup 6 0x2ecc29e847b0f4a040c634825f02de11cc2ec851d11fa31843bd86e318d9040e0d181a500de01145d9853d05ce11ea065c0b3022e069c52480450cb20dec17482e102f6308406586e50e9a0252065c1a714920ba40bd82db02b20b945c7837912ae01142ff838d0bf218fc3328c690f020cb404a40b3834e29244ab80450bfe0e342fc86cd019631b43c080b305b60ba40ac866502f502ce0d489a901662eec12b8117034e29240378199020617842ec8523025205ec40a8bdd06fd040e022838d0bf21b340658c6d0f0219440d489a901662eec12b81a71492255c03785ff034606940cf8c510206176c2c8858d0de60e6c6308033076a2e3c26b86c70bdd040e0d489a9034e29240598bbb033e314412b811703462cbc0378199025220fc4088815006623145c781030c86059c0bd87a906fd032e0d489a901662eec12b81a71492068c597806f0b26032c0bd852305d221d40b3836c819706a44d480b31776095c1968c690f4e045c0d38a4900de06645ee863f0c7a2e3c62882e512060dfa059c117035226a40d38a4903462cbc0378045065202543d38593064a0de412d825f171e31a431f867d02f6315c2918481019602cc4088169118a040a192c329012a164c0d489a903462cbc02286590be2180c1968c690cfa315c24083af0fa2221405a842f0112023c19243af835226a40228329012a0cb4634867d18ae045c409814c865b164c3d38117035226a40d38a4903462cbc03780450cb206640d280e3090e05ec5ee872b11962334401890b08e60ebc16d8b8f02b2190c3898c5108f614842de88aa8653045c022867b0d0a31a462b85910652204c0654329835226a4243825f008a19642f886030fa2221440188ff085e1aac0448457064b10142378c5a822f01bc0d18b2f022e06a44d481a71492255c022838d0bf20dd41948325065a2eec636867b0ce631a43238033006a17dc5c78c510d9a1e0436485ee8c8f06a44d48487008a196405c890b167517de5dd80450ce630840d489a9034e29244ab8033006a00ac0148b8f18a21f140db8821035e17bc36f8d9c8bc71dec24087ec8a6b097c24385348aaf06940d4898f158e01bc022825704be2aa433d84148a8719e45e7419d890e067439544ed910610ba128c06f09da01145d986cd0cb2068c0d281a70a7a11ec57181a3034a2a141ab85b10352262c4e381a701222f3c2c2877311e223e48b488030f221bec3958ac90c7e18f41288a9c89db01145d986cd00de19640d481a3034a069c0908127130e270429e847b0e8616bc1a584ed152e0c843ba88f111f245a440187910df61cac549863f0c7a094453d44ed834e0694571428b834606940378045176614f423d8a9106922794366819906062f443728ab305c2293c806828a882b068c0d28ae102322d62110c1a3034a01bc2f883870f3a11ec4f281a9034e18fc31e804f082a08840198039135d10560d181a51546046457e42e78e660b9a1d7c03301710b9e0d489a9034e292431f863d171e094602780330443343c68587891a0105ee037817b18d5025603781a3034a0252108c34b0f2105ee0d181a517ad056603781a3034a30c458f811b156901be022806f0ca205643608763041a06a40d2800902f50836360913682f701fc342808082f3011432887630eca028e328867f143d022e3158d6480e3006c87b406f82f2068c0d281431b0a17c41c685f9070e1e7c038808b0f02028c0ac820d00de1d0c0bd420d9aee17c41c981a903460e343018397070e08e468980ad0bee35a4234854b14aa1b0c27d84ae82f701bc3a08c1a82b3068c0d281431715028e0d181a5028635dc05181a3034a050c6be81a3034a050c6bb86c502b2304c11a82830596356a0acc1a3034a050c6bb815904722dd20acc1a3034a050c6bb878b0f1a335c0cc81a702b201bc5978a4918da094411a876b1032356c1658c3082b3068c0d281431aee1cfc608823502b2356a0bcc1a3034a050c1cb83871716090c0acc6c502f5037637e8c6a81171afc04580450c3a05e44ab81590c2619b433780dd177505e604581a3034a050c6c281a3034a050c106873f008a18741cb83871aee1e240bc8d810e661c741658d5b048608d44a58c110cd6184a106c0450c3a1b340d181a50286335c32c897b15ce184c106888b1995083602281a5035219c41084179834606940a18d7702b217c4301873f0f1236040bc861307460e844bc84690d2e25a20bcc1a3034a050c6bb8045044205e4106869917aa19cc6634221834606940a180450ca62dec6b481a921e6103c2128697198e0846339808682f3068c0d28143008a194c5bd8397070e22043e5821302f2090c0bdc2cb050505e610c8045034a06a46088671010d056602281a3034a050c6378c6912ae184c3298d691aee1a6434b910c82a30e94309408b834606940a18d85008a068c0d281430116026e32980630135022e1c9838d072e0e1c04540dd843206a40d28086813710fc2104071834606940a18d8503520e342fc809b02f61e0435f8045071a17e40d181a5028636140d4809b02f61e0430e8393072e0e1c0388a550a9635a41d186530c25026e0d181a5028636140d4838d0bf226a44dc873f136e1f5c3c0408b9ad2152c07f8a5480e30a0420a84ac808b180c0d281a902b2086403f806300be17c4108846f034a) (ReplayFast.packedGroup 6 0x69c093898713822a4c543810384be121c39580351196242c05c40e3812a01bc0d181a50b5e16ac23d8ae5151d037e0d181a517b2049c54a40b5812a17fc1c982510e7102ce0d280b30c7e2b2a059c09500de068c0d281270c7e2a5204ac06f035206940598ac7131e02d412d825f154610540a68045016602d403781a5158e06a44c7825f082a038c2ab809504ae2aa433e8ad70b1e120433b866f06f20df40d18a91034e273449486590332148c081810501be05a455c88b111f61ca455982770c25040e05980b50aae02540d281a9131e095c554804500de2b1c12f84150cfa2b5c2c783750cb21fe42d081030ef104a60b2816d109a0412071c1a50352263c12d8aa3034e273401a864115a502d60d181a5016605bc05a40e1872e0e1c12340b5816a06940598ac700de068c5488349034e27340cc838d0bf2038439d83030f021b3429e847b0f4a0a2c0bd852305d2155442b40e1834a02cc563806f0602069c0d280b3139a02d40d4898f01c200cc551803515a6190c0bd82e90f522b1c0d18a91069224a4022819910ae1fc4071865102521d242f74129808a048e32886c90ec9038e0d381a5016627345518ad30c8605ec1748523071a17e43c086cd0e61038605a8129034a02cc56381a315220d240d4898f008a17fc1c98199016e242c07180e102f61ce409182dd17662acc66e831b06fd03860d281a90166263c09480b7121602d456381a315220d240d389cd008a17fc2f881990f520ba41bb837f01b6037c070831d06362ae456f8aa91566141c339868104ee0542071c1a5035202cc4c78129016e1f8c8b4890b158e068c5488349034e273403786fb01c605ec1bb80df01c205a455c8adf0f221c6423d40e3816a06940598ac703462a441a48929008a0664091816b06fe0c7418d8aa9156619cc34080e30e16184a0b5c1a501662b1c494806f008a068c3d587a519ba105423d86510e9219d43094123834e069405989cd05b60b8455c8ab30e26038a05ac129034a02cc563806f03462a4409183490352263c04a816b0ba6163c2c5839b15ba040c05a847b0ebe05e419280b70fc6067c8b489ba864b069c0d289cd0352263c01a802b00522b4c3ac8221876a37720cfc103034a02cc563809506421e9c0d18a910692069c4e680450cb217fc1c981990fca242c2d0837f0eea0ba4366873902f505e60d181a5016605be54881a9131e0e5c1c38089011a091c55840b5834a068c037809502d6163c1cd80b3125217c41c380b515b621943cf86c102f102d60d280b3012a05ac0d185d3158e0c843d3812915220d240d389cd0352263c0cc808f10322ae4389817b05d202d20b5c09502d6040e39d85f1070e068c0d2806f012a02cc0818ac682d706940598ac706421e9c09481a315220d240d389cd00de011432c85ff072606643bc88f111f623f48b4847305b60ba41708ab902f62acc389847b0b7a1e4445886fb0a3a2f7c39c4129834a02cc56381a315220d240d389cd0352263c03780450cb206642f285db0902121c1cd84150cfa19e404a80e702521de447e847305ca0ba4551814d8c7e05ea094c06f0be2068c0d283870e76040e39f80cb8f3e11ea059c06f0166040c0948305019504a60d481a300de02cc08c8045034a1eac3d3841516ba19e433d8086820706a40d1806f016604644c980450be206941c3825704be04c420a866f0cf6040c3cf87a1022f1b043b141038352068c03780b30232264c12f8415008a069412b81310cfa2d1c33d8bd3012a0c7c32c8371056623ec40a814c8197068c03780b302320c7c4f28199034a0e342fc80cb0baa176428b851d0a4614845ab8b5502f62d045728b1108f611cc1d6873b17a21b8c3c040cb834601bc059811913ca011432c81a501960b6c17482e1164205ec58e871308f6038c04a8bd30ebe2f4415988fb11e245a408185b516ae1c54110878f0829040e0d481a300de02cc08c8993033222c42438791082a1bec11040e3808a17fc1c685f905ba1b945de8780819706a40d1806f016604644c9831f13ca011432c8199034a1ed4527837f110a200c48180cb06de038c081885f17a616441cd86790a6a1052081c06f016604640d18afd1682011432c81030d56190420a41038ba602240d1806f0166046449c80450cb217c40d28603070e116c5a6846f08e2101432983d516ae16d423d879f0f421b043b180a3085e2d1a071c19901660c7c52780cb0352068c0378119016a264a065c1a9034601bc059811913260c7c0228659034a1204243839b082a19e42fe8094816701bc02281a9034606640d281a7165e29244d481170166032c081817b0f52148c0718bb30a7a11ec1ab816f025231a205ac7b50fa202d2071c1a71492040c0bd85230f52032c08b81a91352068c597895700de01140cc81a5071a17e40cf8c6901c6097c243816f18da0d5c0b581670f0211ec1bb86510e9200cc01a8b8f0bde31420cfc1a3165e255c03780450be206941c3819f06ae11ec173c79f041a1e820cfc1a71492040c0bd8523019602cc08b81a9135201140cc81298f5219642d2873118da238c33d847304ae2eea081c0cb0166045c0d489a9034e292403780450cb206645ee810319b614d4634863f0c7a2e3c02780331a0d040e0378bdd019602cc08b81a91352069c52481a3165e011432c8199034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4840d48987034e270417480b50262023423d8917008a17c41c38091152e19cc3408a1f0f3d02d618e825708e50246059806f012a00a409081a3034e069409389c105d2148c0d489870f52011432c819906421de423988fb04be095c4588a930262120433e8a88811b02cc0378095005204840d181a7034a049c4e082e90a4606a44c387a9008a19640cc87430b5e0d2c0468a970b0a0c843bc88fb11fa22c42398481090e095c5448a930cfa04c2046c02906960254059806f0242068c0d381a5024e270417481a9130e1ea40228659033202342c18a890cf21a145498131063a14d2046c04500de02540148121024e00d41a585af0e8602cc0d181a7034a270429187a90332216c8b48ad4806b06940d481a3130e12042438a890cf22a4a014c0b30f52025403780450352068c0cc81a5138e148c174808d176600a408d8587132214f423d85af01c602540d181a500de01140468bb30052046c29e847b0b5e06a44c885870d9a02cc4e385230f52066401a84811162238405b4035812a01bc014811b03460694022808d176614f423d85af0b0e02cc4e382e90a461ea432c8b27006a04740d181a913220664598848701bd00d60d18b250352264429187a9006602e457a4029808a02345d9806f012a271c0d481a3034a262c5428125012200d40158029157a02d42c185810a7e2afc3ac8221158502d604a806f0346069454281a91316271c022808d176614f423d83570b621b3405982e90a461ea40cc80b50196238447188b108e612042438abf159219f433c80e68197148c05bc6fd0e5902d60d281a9131601bc04a89c7012200d455e8033153a097c3208ac88123068c0d2806f008a02345d9853d08f6025454285b10352262c36680b3138e0ba429187a90cb2066405a80b71592032c1ba8257154a19f433d8abf0bc60242065c1a50332271c0d4898b03462a142d880b715920d5c08184810202150c55f40b784be121c08140b580de01140468bb3012a14fc29d80ff1c3102360d481a5012a01bc05a811b131604944e38045071a17e408385850b06160429d8091157e2b0c3c08671011a00cc0918a9c811b01140378095016a046c0d281a91316032c5648659016e022404680e11559048e0d28abf123a06a44c58035005600a455e87590bde0ed43638dce816f06a40d2898b090e097c05b890b1679041e0d481a5012a01bc05a811b1316032c56485b10166271c29187a9008a19640cc819c8197069404a806f016a046c2d880b3138e148c3d48045033204a40658a9d029a179c1a881a9034a262c4e382e90a46041c01a8122829b025403780b5023606940658a9d0352262c24281238c822af2065c04500de025408d8129035206944c585b10166271c17485230f5217c40d18199070e048c2408abf0cf202440a6873b0e7a032a0a6c11b034a06a44c58199138e16c4094812309022afc33c80910cfa039c019825b0cb204043bc816711ee23140824129834a16142c180910cf22afa091c03304b6040e09485e7051202da080c1a9034a262c32c81990bb6120455f867d0cf2039c048847311fa1de205ac0b300de02544e382e90a4601140d481a3034a26445428587016a2bd40198103020212042438b271662047633e82790261040e0d180b515ea06a44c880b3012a01bc02285f1070e040c2408487164e2cc43d0879f0cda19e408b4103938e068c0d48991006606945428587125e0ba429187a90cb206641c685f9077223f42f38549056602443c08749226d02d604a81a3034a2a142c381a9132202cc03789c705d2148c3d480450cb2066405a847b0b5e038c05c8b24820301bc04a81a3034a11ec08085af150a161c05989c70a461ea4022865903320e342fc88b111f60acc04881230f0104061c685f90e761e045e740b9834606a44c881990c8202e2071c035090a037e1dc85e6816b068c49780b5008902e60ce8b30816b17c41c382e68167025403780450cb206a40d18199034a069c059811b0b0e04844c889d9166602d4321863f164a047459885210f561cac465890311620b6c2d7846102b102d604a806f0166046c0d1812115ea01bc04a80b30242069c0d1811b13b206a44c8803304b62ccc0228659023a02e40d181a9132204740d389d90066096c17287e71216231446586af166218f40818b248167025403780450cb206a40d280df016a02cc07189c7131604040a68487090a2b2431e8abc829b06a40d2898b153a00cc12d814d016d04060d481a513162a7401982e503462a1432c808902ca023c560816915921cac46587ff020105a62f881a90c06069c31e804f08e233840a8c50107b505360d481a513162a74019825b05ca1f9c48588c511961abc564863d157a040e290810681c7025405a86fb00de06a40d181a5034e049c4c389c101c629ec172825b0066040c549863d009e2a1c6808521090a053441881eb02a202dc3f388c5020d05460e381a3034a0e5c1c380890476092453f414d834a06a40d18987090a069c4e085210be2180c4858853016e0fa404483c708b211c454541038346069c0d2806f012a049c4e081a9130e00cc02286590e562304465916902060d3c23d87430421040e3ff82e5020d02ce037809501be011432c80b30c8605340d481a5138e262c56481031579053604a806f008a19640d481a3034a) (ReplayFast.packedGroup 6 0x67e315819f1d7511c616581d8833f18ac00888f3033e223c41088d310c606d436d85450cc23c6a1b6c7690e890a260da8669115e207a0fdc7690db60dc446a41d7859a0b520cec6331e0d03c63198efe80d706741b6861500d501ce5038bbe80d712942588609051212ac25680d901ae075c1f4852b0b7e05c4400860b001610d4035807303f603c40ee86350c76092c24c41fb8a56142c0fd8fea85130e9c14481cc88cb10b41f1875888c3087c22d443d896e3c9a0e6c43d0c56073222dcf15096e3c7221ecf05096e3bfa21ac1fd01860ffc025442f8c1207740ef81f70c72091c1b4c3690e3910a61ac815282f310d40bc441583fa07721b7c35906dd104630484ef139212aa204c423176e1bfa1b7c35b03bd0db61b7819d06da18540eb43e98992058406c4253834e0fa20ebc1d709de13d427e8609019609fc15c80e704a6076c1cd83d916020fcc1ce913902e20fa60d280d087370f541cd83e884a707dc0fe817304a5075e30484ab22362f1425784c9139217040eb8171034e03421f4c3d513fe19321e4c4ef07ee0f6a1dccf1f14ea3c4a1becedd0c523b621b6c615033a0dbc1be836c876b07840ec43ad843e125c53a437d8c12032c1a582ff06fa0044305800b00a2018c1d68a7510ce435410f8214875f0edc22485fb0922124c50143ad9dfa18bc789439b84ce1932116c22d044e054a1bfc62b0c5e3c8a1becf010c5e3c7a1bdcd350c5e348a1b7c19d06de0e9c144c60906960d4413f82b905120fe41fb913901ae03440b084d685130f6c1ec85c70a0e1494144436f86de3bfc1bbc62b1e2d0dbe0ce836f10020044305861506ee3bf4780842d14ea219c43d8b971416014476283798a9a10321bbc60900221854317834b04fe3c7c78982c914ea3afc1bac86921fa23ca1b8c823145d067e20b8897033d0dbe4008ed31daa182c5058ec10a9a016c251889310f6103421686151dad0db676883578c563b621a8c2c904fd0d3e31b871e86970b2c13f4349913221b40cfc4a107920ec20cec19d033e0cf2173c2e71dd5067e0cf8325096218b430484ab09f618c4791419f864a0f1c24d86091dd2067c182434186823ba219ec1cd067a18b4775433d896e18b477243299db612dc76a42e78c5a3c820e6cf21096e3c5a0cec329039a0cf415983250c5a18547718d1b00223b9c2168a750c52219c4368eed10f6028c27d8eb1033a0b9c7614329864a073419e82b31dd23c3c30a8d2d00223c6c2168a750c620ca4433886d1e463aec43d84fb00420b940ce8ec8864b0c9431683418c563b82192c3251dd10cf60e6833d063a041e3168d2d0c62041c791433d9dd218ac770832d9dd2346c3148eed020f13ec0838435087a1c8408d856308222bfc0b8410789f6018c30486071752107c08385590ac6117c0b887350e36231c38f42b385c23b320e6c2b31002073417043298c62028c79141cd8c5a3c3c30a81cd1e350c963198f0286430fdc27983da863b18cc18dc62d1e050b863168ed885673b3477483010c563b8417082b2860b18a477643038b2a167421043019dd2018c31585dd1dc10ba6172889911290b9e02d82e5081600542258b011c710b9602d87c885c31364008860b1dc63b9488d83db08960f7c1d8886710f6282c76182dd8a9a2efa159cee31dca1284008888f10c629d430a8ee685173c4c78c80110942223c4318a750c2a3c7a144c52b01ad09e627884aa84bf3b343188edc84b7112c58042578ada041c3878422833f12c40cf425180ba004412842539fd60342128ca6f03a2084a0e6c01114ea219c43690d51046017410f8213039a06c2124c3f907b5067e770819f1dc908862a6805b21f108460c789fc83d70f7c1fc804303ca38fa0cfc4fb0955067630484ab095e165429c85670812112c1eb8aff07e605c20ccceb7085a3ae20bdc0110a8a0cac43681e5104628bc7214179887a05c20b7c21f1e2905b60a48219010905ae21283df0eb105a60c784a282cf1eac0ce415980ae1fa20a6c0550fc104c6030833c8253016c42341258c4a1f3a091c3eb0fa9048635e885480df094c037411d88722e9a08dc6cb095d045e00f8a30820f1954354408d8c42023201ac35f0069019e0338464820b173428641038c422d0a080c36b14c1039e294865e81c7187c21440e18d960a0a06fc6270781032e36582808173169c1a040b78b3e1e0a05ac57d0bd215ea059c2d103bd028e36282cd04fd025635f86f481230984120408d84560702037c69b09d5011608282b7035a1fda01ac7570b861e7a014c5f1034606941c3804500de023423d80290f3e1e8432881168053068c0d2806f011a11ec04a8029024e04840228091006a151c2eb85d30166069c4e082e90352261c48b87a90cb2066429e86510e92028c3098a890d0204c42178889060a02d2048c73b0a7900d60378029060a068c0d2806f011a11ec0598095005204840d381271382148c48b87a9008a17c41c38091016e04c418e80350b0a160c54b8a8901461e7a01ac8fd0cb2068c0cc81a50bce1de401a8a96816f06940d481a3130e066405b85e70902121c544867d152502de0d181a5016d0246059806f012a00a409081a3034e069409389c105d206a44c387a9008a066405a8131012202de2c28583152e1a14544409180de06940d180950052049c0cc80b30f52)) (q (ReplayFast.packedGroup 6 0x1f240dd8881141907ae25b81ea8a3b1ccc28e46938c5a42ca342c62d1f891a0602e840e8cff18b4853457b8af612dc4d284a08cf7152c33cc057176119de2a690368ceb152c22589f28397087c0d881cb042519ce11a821f00b2084a338c0590f9919be2e4879e8cdb17a43168631215517a62f490308cd718c431690b68c4b189481d45fd8c5a428a2fbc5f70bfa3f0a334c3091449199e14290da8cbb014c00d81650cba1f02332c7050e8d121e02e84868903015424046618ece1d122a1c053003605942a187c08a43148438d4289850a0a2232fc7330826192c13889fe8cbb1fd407546478d3e1d1a31dc01b0c7313940dd41f18f6207c231bc6b90e661bd231ac62d1ff11896314903e8647195488241f190e62d2c0f8832303ba070c1308361168a054a2fec6311f3107ce55781f3038623a40e045f78c5a18a47ce45f5968a0e522f4c6292069179600a80211ce9147638f871b0a3a446a2f1c75b06be1e82083c655020d178622b85808bb7016486980210f8d176631690888baf153402d842d00d517563168f5c8ba73da43168f408903007424045b58c5a3da22d8c23b013916be3168fc08b5718b47ff45a784661f7a2d2c3df09620ec22b4c05d0ad1164e2f684488b23445c333416f888605ba243c1fb090d161610f82128b0308e43ef41fb885a07ea2bec239042d15ee1ef8a048ad343cc405812e80d701ac1d940738a9a016c3e488991102225426c8072892b12540ef455f8c5a3f3a2abc62d1f69155600a8e3689031f1424045498dd61d721d5c42d0755151e10f854686eb02ec040410786ea15a42af81068a8f006c2a2c239148d09461288248875701741d54543900e04ba210c3f914090dd62118375084114fe44c886d03d514f63168f888a7718a47c5453580362f22291c01b0f59148638f851d86ca21aa28bc05b0a9a43a21bcc05b06f1145621684a48a1b016c2288461175d13ce1ae819289d7138c28a44c9884a11b2080c1010ec9129602d854d224e128625b83ba893f12dc1e544998b9e064a1e5c3d1079626c224bc4251499125611890ce85131d9c1444487843e208441d88f521e1120641d8a2c88c3007c5e4445b817601fa223c633085f18ac80b43b98092011c1ef81e110890ebe16881dc875b3fc43168fcc8737008c27182e8867b153402d8168865b016c2a682e5175d0cae27189de865317a42fa846884cb0c2402c8a24833309940a9406b95a2219a021c54d12ca127a01ec5e90be6141200cc06b0032010c30a803c82df111c0b8403d807a05ba0b0c5c1167100f61d382970c16002c0318199007a0b0c165827502c106661cb85f90c0606940d4819f14510586305800b00c6282c5a286090c0e054c0fb81db075e237c1ca8265153e021c0b080cf138a12b201ec1dd01c207dc1b7803c82df18541428199002220045cb805102de116c24c846104bf10b40da882103f7105c87589ed136905be4008b9700c201440cc8011050a07ec0b783db22360f7c22583b110ce21ec205840f092a10b42a68ec682df0a140cc8801172e01840fd84d9002205bc1d683b114ea12541ef8a051d8d094658081fd03b60774073839a83f700447858f0d043e06d44108417112e07ae57583b083333b5c1948ed510023b4c2168b9700c23b040bdc54d11ba43ca021c06b00321854304817b008612c425584ad09f613f429c880104be2e5c028806103d6112c580819883d700440bc86311e263afc765840f00420b9444041cd82ae034a0ccc609096212ac2178011050a05e43188e471e263c7c0f280d30366055c4108ecb082e43ac02d8a5082f307ec776410780c605e40b8845f083d010e0bd810705660a145cb8061033209240214199802213ec0e686311e263c7c0cc842d043e09420e6ceeb1dce3b8c77681cd09063bba0cccf1307723b2c172886c820f05ec083832c8087010c1ed417b972e018c0308051050a0cac243801103320f6c88d844b0942010e1ef801102f60ec4021886d104606d424081eb03ca10b4721428b8c6218b47914199850a0cf426c817b092a0664280828b0c623b9c2168ee28333004424b8198890f3b3476b8e371da6003c00b842d14d10cae12483f91602112c24380110656128622d8461036a20848758499085a102a24ccf11096e3c2a195c01109b20cac0f0804d02120eb40cc8495092f12844478899103a1f240da802109010cae00884d9065606cc41088970942125678a842d1e15121e76a8ec1140a3b4a242c0c308dd120610f8ee686e318b478d417b802215140bd886d06e23b9a21ec26d04e6020a1d6c0110a8a05be4368869104643f40da84a102dd0a2e145843d1e310dd62318178864b01fc24a808483f718a4774419f866e08ba00cc06b064a18540cf860903f612c42568539172e014403180191da23c0477e8011043e10b44ed90f280332e5c031862b1db200442408375075a00640118e34890318ac31781fd03ba0b2c7914465843e016486b442f85ea14ac7f543ad9e363914787805d08c907ee30a81fa86ef06940d4807e86af052409641fb850a20041ab862f0c563c8c165842e839b00440fd419f839a18544008285033e0d5e7688efd1e0200441d6419f90020a141ab819f06eb0afc30482970592028414181df03ba0d6c0fb8152833f0ddc008819f1e223c7475e837514e9) (ReplayFast.packedGroup 6 0x15d42b98061030d02860d188030e0602845cd4879802206ca43ac1a9034a0ddc0bb808090e701d4043486b834a069c26680d290d300340f290da90cb35842a68dca90bf01a409f485b87de0542018c573028100b61658af0805706a40d3802d133200ac4fa402d8352069c018802d1305215e21282b0908b215c6f188451bd9215e22884591c0500ce0d181a714322c3c0198b668ed72df468d40758f5e01d2047cbe51342023c58440338352069c50c89a300662da203ac075072e0e3411781a9034a1dac040800900c2035432888550c25211622784571a451f6e3ed82128ed70e5c1c68615045d0ee603a8397071a08bc10c81a9034e36246e5805d173a0024030805f01aa347c3b5802905fe0854419881d077200341298ced050a284402343b9877206d240fc4571ba91dae3288d611b9617c42fc85390aea1b1c30a8d890352069c3b5800d19da17be02485ef008d1dae286880f1b8d03562f885f90af21daa03ac177072e0e3411784450352069c03a8ced01aa07f402340d59b4a06a40d3804907f218cc6e3407582ee0e5c1c6822f088a372c02e8d8900ea08640d481a3001a211440f8da5002e12043e28d1f10760352422c177072e0e3411784451b120034422485387260e5c480484582ee0864212838d072e08bc2228d3d1b96005402e87c90f8a220441d8856903f44fc2ff85f10346069c1d083a501ea03dc16885028f3b005c3ce43b9850a094a0bbc3b900ea08ac0bb800a8ed700a42ff85f103460e34301838710891a0e6d88e131a8a176c6b643b980ea0ee4212838d072e08bc21f86830cfa1daa1dcc3a70432109430185f9080a112411580750772177440f88530be206a40d1860308d202a240fc5dd080a17c43018397070e11a45c88b81048e076c0f090f11042207c87590d510af43cc10a853905fe00a242ac5ff0be2068c1c686030bf20e1c36486cb0ae600a4422c131062d0ee62fc8603074e101403a8449045610940d481a3072e0e1c12180a70432214c1dc884490a7366425f8d16908b10145c08845097e34046dc8a57220228b2422cd2d19be346c11a8a3d14ad0ee610c83b88ed708646c783b91b1e177467b83a70bfe180c2018de307c61dac42243b98352069c1dc424d912e43ac12644d389a2134c0b8484d8d8a09fa424c6bf1555211e2e385069063186c418409589aa188c04a483193a61ecc0e247858236204429285c70a151dfe16587a08b3f1dfc3c2855b0b3e20423d0c1dd04c6077a393c335062d17263d087270b92046a417c3f500950d2e362834a83733b8c774844f1dc106de0db81b90ded168e30d85a283230d8c07c81908d3b0c3c34e419986c20662204c35905a50a7631381c082871afc14e840881e709d408d8811019e050c0a2806501e520b6177889a88530bac21448278d7e2742411c77d0ca22ecc3ae85c30b2a15d240cc2bd052209fa2c8c5910425205e17f86bf05010316062820907fe013a352c0530d49205640a88170a9a153c8334817a0da154482f48159f563e942a58fa29027204c7c68f870a963e12409d0030aa2153c7fb46778cee41047ca8551205919de33b854f0a963e4a33bc6771f3d204636584ac84470c0c111480d859a1c8a401c4ff059a03f2400c6c505961c8a24cc13f06c60a0a055c0a7093202aa3ffc6cb04fd1fee36282828f030594799468b90922412204c12505010cfe3458687067e167c3c042238a4a102209ac135078a088c25647f9826a0f04292887e8fef0fcc53186448feb153c2a147ef840e2c6a192c1570649197e30b865e82cf06840b347eb87462442191c3a30645095e32a82568e9f1e9c3a7478f8c2e1e3a3a6c6330e8111e630b874c828f1b0c1a5406f88f201ba08ec6530239040608081468fd318b474747e782ae04fa3f2c09d0a720bfc3f1c163028d03460ab80d0813714e404d908e8fc323ac23647df80220e6a3eac6bb0ca21874407475b8efa1d6a195c45106551f463158e688f9f18ac86447cd8c5642aa3e1c62f1fb11ed63da86170f8507ce30d81f28f87094430a87b5960209241fc81fd0b8e192c29485068f5b18a478147ab8c5a3a9a3ced0d914ad01ce00a80728cbf2c041fc865e8f2b18b483f4793801e39ba3c8c3a311391e3e35c8b788d1f1df4347478d803a3ad23c5d0830f0f18a483f47838c5640c23bdc62921051d6610f87588eef409431490288eeb18c4841476f8c5a423a3b6cff50c523fc235bc4930d6d1dae0f086488eb310b415846b784e21ada3abc62b20951d3635c87330ddd1d2e3148f608e93139432e474794d61d04814431980b20c623a2d0930e8718a484747418c5a18c484c473f9ec21cf63148f5c8e6b427c314909a8e6341fc316901e8e5b3c1c395c62b1e451ca63158f788a7714ec7c4471b896e19d238cc5c90f31147635c851c8e2f0a74081471580361c4e02b87c48e171c2c800470f84663c5a386c62921651c2e3148ffe8dff18c437f470586d61e8237fc62d20111bf60078e6c8de718a482546eb8c523c92374c2390ce11b9e11c805516dd1a6600d80570d311b9635d91368bc71df42f18bb28dc31df437b46df88c6446a36ecf730c523dd2368c62d1d311abe01086988d57016c0298f0a8b5716ac7e846a98c5a3a7a352c165025d1a6e2a686968ceb19d45e6453f896e14fa34cc54b0d2f))) (q (q (ReplayFast.packedGroup 6 0xdac0c9423d81da065a0bec2d903920ada04bc8b70d1608f2037c06f012e0d4c0be457786261d941b282828ae31704237407188ae015c038450b898e142c1e2455d901604b2285c4c70a1514de1de850b8c1212b2283c41b0c0e0f1217dc61921f62e9417d8a3f148913de1ac81a6805300a442444d38d7a133c25544a78a320ea43dd443f8e6e023a214c35d032d064e2e8819288471674248808e85fb14dc17e8738881716dc0728b7687731b0c27b84ae872f0cbc1ad808a84bb0b2412e425786c2095a0bec84b02f90e5625386f68727172c281438f9e7e3d242708f42871b18b47bc41958912020a0c8c19103290e260088a74864320ec404812c826b133409a40f38ae20b5407988ba827b200c27f8033027a046a0a5c14b0a3e13f40bb83210b8205845e2855d011d07e608480f683eb07d40fc808a870f12241fd83c084ab171c1e0848904a905862558161095d0dee41b821482630e9409843778742168c10387dd068b0fe402542d7a22a0a0a09ac13509550a36141827f06de050e197808a805300a40a1425d8052209a09ac0290269095e01485f4833300a40cc425580521fe2129c02909a5088e0148222847700a4214422d805220c20b7c02902dd07ce01481f2820f00a408341e78052095a0eac029045906f601489bc824b00a409241a9805227520d3c0290f65048e0148122834b00a41ca41a380520e3a0bbc029071105c601482d682ab00a414641538052055206ac02903cd028601481bc811f00a40b8408b8052054a033cb93096e44a2019c2cd0ff500a603381a5035209744578028805713ec533402980ce06940d4825d005200cc439842501160dec11d808f006600a40158535110202847048df5015b114415740a1805608ec00d8033011e014c29a88810be200a42ff80a10a1618bc6f18221081a379c29c811a811f00cc0148b708117017c43f40338be202842ff80290066141c0474029806603543628067034602b46bb808b015a17c42fc857500522dec17f823b0056019c0d481a704aa339400a8b6f0462217c1a240ad847603540158067014217fc2f881a90bf2069c05681d50aea37f4014805b05fe1a0c16582530a0a09540ef817719f1075606a80670d8a068a056c0670d8a035405681a38caa28ea056c0d50be217e42ba8b7b00520bfc0158067047602842ff85f10352069c0568e030bb636b416582530a0a09540ef8cf702ef08c400a8b6e815b00a417f802b00ce08ec2f881a90c06069c2a680ad089611a42378255221a228c1188021002a075467440ad8052019c05085ff0be206a40d18397070e05dc056824304a61d8428242538d8a019c4008755147505de11d802905fe00ac2a68543072e0e1c1238d2d0bb6075468d40d5871a0e1c0198576811f2914033403390d6019a015c177006600a438187af00ce06940d4825d10e605dc06a802b034e21444358771053e023c024889b10a505de3d78067034a06a412e8873088a01845c6403380ce06940d4825d0be217e443585748057019c43585f10bf2019c0d281a904ba0e5c43984450f5e0e341178ab70aea00a41c383770112090405083930c06069c12980d3053e09d40478049041611bc0bb8233005600cc1ec884486ef1ebc03381a50352097443984450ed6017c5c641778476068c6d68d5b1b72115c0b28239161d03ee27d8a4480f3115c205406781f601e403381770cb504c6363913681f717e43018079035206940338177156e035442a8895226e112203ac425146d019e03c86030bf2221429c806706ee03ec21f844900ea04c444a88650bde373a1bbc0591ac2068c0d288850a7201440a04067847600840118015003636946e38ced1a3e1ec403383b906ed03ee442853901f604c62ff85f10346180c09840fb9112112c2118dcb01f6207c68f44239112112c442853900520e341c383170caa018c21148899112372c3de90d5110a14e401482ff0cb6086410a488980f210945104885910a347c02f887f1142221644288ab1b9e022444f888b1111227e11d801b110a01e42128dcb00ae43e2442c8ab1b9e06a40d288851ac2222c4574885822a22ac6e783a500f2180c2fc889f089217be06a88550ca21ebc6c485ef1109227e4558dcf00c60e94005488991120bfc44f856d005122c636584cf053e1bda457c075156d22ae24d85ff034a17e40d3825301a60a7c26b443f80c601e421f87af171922864508d1e9153138c01181ba8d1f187434748a58aa2150a2bbc3170aed01e60d481a5010e01e403a48a38352068c3e48b6f110208c4207844b015922860338b88913f35841848ddc910b0034442412b80360594095485f846a35da2bbc0290be2068c0d285f90aee217c2b948738352069443940798352069403c489d803e1f1244dc075072e0e1c123837780be0dda44ac00906ed21d6328839f1fb908ee050823b00c234e40318d410352069403a8087084a069c06984b102f6351443586030bf2112406a8855001244da11dc0a10352069443a8377047634f2445c1a3034a15bc03481408477097403a408f8bfe17e48a3402b8056023c11d8d00911302846b08d1f0a8634f22f7c1a9034e17ba442c01110d633b2441c45705b9028605081a30052069c38180f490ff01d41bb470384ea094a047c1a90346023a050c03f0be2068c0d285f90142) (ReplayFast.packedGroup 6 0x1af4141431f8c36082e14d81ed1636213410581c485470a8c356409786aa025a095c053025500de4118036808b0b6c022430b80b20c8216fc0570f7d0a9e02e8584853b1b1440642878d9215da136c31109310236313808c813f173c04f423d86c608f2092c2a7024908ee00883b0812b0a7c04a422b8c2e18da105c2ed09ed072e36185de839314b421141b78002072a06fc05d21ed0236071844504560234081864122920a7442080df12aa190434641b58022087c410883b21e206d410a821305be093c1438347061500f6391871d007a1b842e58529011d066e1d485890df20f9a0b3c36706c203d20a1c48d08dd046611a8ef8820b01743ed40e5817a022a03ec38f00fa40a4271903e80fb1394274902080f718cc71e40779f3218ac7c8406f8c5a3cea027c1550f6d00de01b86e480730d6c0d240378d761df4209861d0dde0bdc24983a507420cdc32c86cd0e7611e439b806f0cfa09b431f863d011600e41af835d04760dbc1ad875b006e01ec2df8502806f013c26c80fd006d013e49a893d126624c428c83a9071500de01b8945127e257c4a68707039203947a440378b6e066c01b897113021e944b140378a2616dc0cd874f00fa251c4908941129e032403b8037039203940278e4a80fb1e9c23e858f10ba16843b9407b926e25844ba896f12b625dc0cd85bd00f900e62098493066e01bc13686bb0efa187437782f701160d0c31e86b10cfa1cdc23c83a50742194432c86cd0e761d8c3ae8a9f0b8604143698705087e15fc2cd803900f624dc4b0897512de259c0cd85bb00fb1e9c253407b8072144c03d89170336162a03dc74f12b2254c49e831f0232102a037c6bb0efa124c03781b7011901be3be861d0d761bbc249841305ee075435d861d0efa1bbc3288687074a0e8420982f709261cdc105834d0c920ffc260807d0cb21b341c2807b02de16a40a187970b8217143ae823b06b601bc3a7897112fa25d4484851102cd0d36249877d0ca21874343807d0d761bbc39b83a50742104c17b86590d9a190c0508269088601ec0b784c10b52050c3cb85c1108a17143ae835b007201bc3a7897112fa242428c81678b1a059a037c91712562464491892712360394037420b8ca21a1c0d68649014209a4105816f06de1e5c3ae41ad873e0e84248840282fb06b41a6817c8b1724944968927123e248c3d3858b0ee616cc23b87ec898314a4260875b0e221b4a260c5970b7e023a249c68f0ca218743be868909261aec37784c108f21cdc2f18597011d1306328861d0efa1a2435d86ef08260bdc35981430b861d74189825282871d6c5d9879702850e2e2c584c107161dca422c6510efa1aec42285c304ea1d72422c27517651ebe3d78567011d184e36588810f9621dc40e821f13ed00d6166803309fe00d430947d1828e0b2c3e846138d961c8a292c3a1059a1b1401985250c250f4e3e4886f11020f4c1a4451b8a9a19e2129c2930532022a08ec61f0872146c08e8252907b105c44b81ea86430c64184832084a70f141e0848b04a520de216806690630e8479f862b1e8d209e02f80bb0155207e0ab8ab6901701542c2464f8efa193a401c109009120060068a22813f0e841d1809f08d500e648f874f12b900de01b8039120d1e963d284a788fa162425347fb9fc612dc80347f98d960b243e8827e8dc317b42fd8504886710cc04744138d761874370420f841e0a6c2e8885084e31ccc30384130c9609c4105475b8d7619443ad47dd8ffe1f4635e80e08e3f117c52d466f8e3e1c741af866e8d7b0cbc1b787a10d791eee30c81348f670a5c34e47b18c3617423d7c4af095a1dfe27a84c7011d1dc62168b7f08191d4e313829b0ba209fa35ecb4501150e5635e875307291dae16582d48deb181c30686f48eab0aa432e470387b6211c1ec42558c320952341c6cb0269196e08480f4883f440c21d80630c0e107a301c7c90a7d0d4614f80a2844b0a7c5a941ef85361b140f6800b04fe182c2e841ed85362bb20dfc1f306a100b601681ef0536180c140827f07ba0d64199817303da08940df4571853e0d2a1a8c70309b2003c00885711cce1a0c0308e5700c6399432d854d140a446c22582dd10fa43f425084a31cd612c414f86bf04fe0d4406b82b922711c0e008800f0d06018c73280611cae15c4733805f1c6e277c22b8e688ae30044007865b0022003c341806300be1c0c88d8bc51cd215c431484af0d8639b2381c4fb1cda18a4734468b85720f72341c01103e6003c2ee865b8fa2398a301c29b06a104fe1ac8363027d02f602f80bc8bff022c0de8201038107b616981ed011517e622c85808beb41647d08f4d1de2178482943fd83fa0ff22f8c05710790f4e1e9849d081d17be362881906960b2c3bf8283072e077a2efc4fb0b2b12bc299c4ab22362f142e085951392023a292c60d22361c8c2e6835f1691041e031810684770cbc11d43f18a661ce21c3c61904921c241f88b010a4a16742e38387011d176e03181e68ba30d640e281c305da069a1fec39f07fa09642ef804a8b47111412c457d80aa15f212aca450ec20fbc12a4279898a09e213bc27504ee2a7a214c141085205122a4c5491ed613f4841454989f613fc7ab43538c12181c13a854885b312ac2ac81528447046c1118810827b04f45098802856f0a043e981a48327)) (q (ReplayFast.packedGroup 6 0x166629d85990aae18a42d7459980ee0ebc073c5990c2a0f243fc84ab0fba13d407387f7011e272c2378b010739166630a80ff116216644e2453d80ae004c2c743af875e14f431b8fba8a7b14f4337cfb10c9f18ac7e1453d826214f21d7c53b00ee155c1d786239f7618a47dc43af826212ec3148131075d16be3098fbc8a7b155c28ec629075d12ee7d484871f7d0aae427868080ef155c1a782ab082e01dc25d44d5842a0d2641c836c80ef3e7c03b8349077d105e1a78f7f1f1e155c15585f7097601dc7cf8011082e3e6c02e871a882f01747cf854b0022105c795851d09b22e0c0dd89f1002a0fe472c44bb869e3e542fb834f055616bc03b434980ae272c76142ab8bee1b041a78f7f0aae0aac7c788751f2e3e64315805d043e3e4442d83871e563964006801513f10aae1a785f71efe0aac24d80110d821cec6ae8d590aae017425d8f9b096e06d47cb913707420d247c842ab869e3dfc39d8d5d1ab217dc2ab8f95026213547cb82ab1f35135609885ad1f2d12ee2ab85ad09763e5a04ac62309aa025414f87d705fa1c9c37b4525888a2102290c62309aa0a7c3a843ed8e120fb412c447f802e21a21a7c67d0bee0d3c2ab86c508fe0e7c30c888d07de038c32b447f8c5a21d433e8f891f7a0e1c02e821f0b96397223bc6c50cde0a0a1a7c34f0c9d105e39986b908fd0d3e23b8417069e17da23fc47f0a0214821a7c34f0a7912e6258822b853e08aa1a7c67d0aae054425c80110d0a18b47e08f31096e00840c7c05d031e04da0a8c6c5059a14040a8834f0a4911de2fb84170cfa11dc2d7c6c309f605845d544b98fae0a7c112878f058e1c9a20bc64f0972105c29e44ff896e0d2220bc5f709fe155c316873b082e16b47de44178b5e12dc7de8d751af206d61c48417036916b610f828889ff1b043288615101e19f2273c7e1145512ee30a86c10e661df401b86f10626094a01ac4ff006912e627384778c5a3ee2155c42d036a105c8758389136a1a5487984b9097611dc2d682aa89cf139c33ec6330c5a3eba273c4e70bed177e10f859f846619f440544e78d82177a144c42d00220a24258859f09ce1d9c142878e8cfb440452b464f8c5a3e9a21bc43702e102b621680ac8c6f18bc7d64613843e017421680110c260d9420684b10a722042129c6510526094c35981d50c9d06d602e81b48b1b007438943af89063ef2146c28d220902ce1d780b3014600cc0fb858c8aaf155c31b45598ab222322abc5ef0aad192e362875303d9191610f84808c870e7c311829f09aa444c06c463f818208240234533896208aa05bc22b016e1e3a278c29b0ba100d601a811a87c70f8c11d40c589e212bc25381090189147e36584fd0a66147a31bc6371f6d155e2ab8f928ba31ffc2e880ca809b1ffc065835905a60bb4177804c8c7b185c40746378c523ed2101c2a10405173635e827e8a6f2bec04542fd870614dc1ac884d16a60bf229bc38315da1f5c17ec2fd0e7214bc06b45078c66423a27cc62b2085131e3158e78832317343cc40f7832203da1f6c425096210348928136877f29143b083bd89b2112c3fe435f80ba085a19ac35f0f3d02de19a80b68243188c265812102a60ef219fc61f067d0b661df83c509160b6219fc653067d0fae1f683ea89571b2c2ca4411898e1dfc02787af02c20f5a1f6c4c307da10441de43eb87d61c7c31b834708c613e21f5c4330c1a12ac26184c707b60fac36f808e8867141c27a84ef0866117c1ea877f068e14da283ca5b09ea13bc219877f068e141a31bc71f068e106a1bdc21f06f510de1f584370779182617b8a3e886f122452d435786ae0362219c4370865181e30a86b11481142e2df85c7083513e6285808e895f1b1c047815509f212ba2f1c6c30269172e006879c8b8718c474345c18c623bea2b1c3090fe912b6141832f04fd11e63188f18868f158c1a343f183ca21e20d7c21f147a06ba0d4c2c903510bc607382f107e20f6a144c22b051211e224fcf5f096e3d621b2c3b309ce219c14290d5143a032a1a4c49f0f920d2204bc6a3012d0d4e39c82fd0a5203e2181c6070d920c4c07080cb06ca0d4c52f42d98c12181c2e0846906060b6425645c18c122182181c3030a5a023a2c5c0ed014d12662c58498835f087c0d745bd803616a22ddcaeb047516de08480d28b5312dc2728a648b4328d40e9459f871210b44ee44278b3e0cec34e4373852e2f2a193c3090a850b8e1e9842714e621743f885a1064e1cbc1b982e30ef21b6a193c6d90daa0c9c3bc43d38f4e1ea436a43a987a60ea41a441b385fe229c0d9458f8f7a1f2443d886d14a10c86190827e8b1b0bcc1cb458b85da0bcc3ff40ab870a02aa2c2c1f503b515fe03087e680ff01fc040821910ad15de22b823922191566165828d8f4218241468b4504fd13de34e88510572022a260c6c905061d8c140833b05d6022a253c7b301160a4415d88508933082404540ab84de02aa221cec300b63b8a21fc443004210fa221c4431d62005c71a4443803a006c22144938042007475b44438026392a21fc01b002a38e2211c45713bd104e31690688817003472644038c5a40421f3d06b0c5241a21c7c6291df50e2e316906e86bb18b4742435586ba029a0bdc42502f50d3632586b70c8904661a681191dbd0d361198239202d0d1e2ac808e8643) (q (ReplayFast.packedGroup 6 0x68e0d18253036e017401f807900ee22ec14286c90c5a3c6c10f827903a227e2129c63303461a6c0dbc633007e01e403b82d5117603cc18a81b7007e01dc45d828501e6094c11982790d25094e01f8077062a094c019805711760a1415382330c5a09e484790bd1ee6148c23f889910da07ac31f42a7807e285403b4253807e01dc45d8285046618b41298279854e087c5e042538c6242fa0dbc6150cfa194436481c7048a092c3a08a3b00660b1c8a08253036e42241198457129106de02b801d0466252422b90971eba416429184b7146e226420384a2834718cc01f86b1007e18b400e907f0cfa01543e3827882e3054433640c5803a0cb203dc62d02f63a3a03cc63300f600fc03c80c506361b1c09881f9001a005c0b8805b0606163c1b8417180b211e2062c07900f6031400881a31c7a05c471d41a380f201ec01f80110d8e068c0fc824909f617020d1c7bb1de1031603c807b007e031471e8e3f00b6071c71f86c703f204c40a58e3b1c8610fc2c740ff81fe134c30b87d7053e0e52062c11500f6284c0828079007e071c06281a307f22c04124813109ea13bc27d81b68347045450980c50d8e1eec7788efd1d6a016c010858f03450c0e363813102963bdc75980210d9d068e0988f0080f30c0c03c807b0022003436387bb06b905c626681a3088205c209ac61f02690c0e03d807906060794029801d0f72209436382330b422dba181c053026200743de90d50c5a0f0475042798782429a0fcc1310d8e186407d83ef086e132c26182fb08221ad44ff876080f318cc03c803f00f61b1c0e3814b02620fe412484ef09f613d408287b3009a023c14f8609068a1fdc181849880f301e4008807b007e045450986c7038e03143dd8f4d04660594829824b048a416422b8b0e81e313f40fc407980f600fc0788259084a0e1c029801d0f2a1f243de888121aa04c403c86cc81e300fc03d86c7038e03c40a5813107f22c0412484ef09f613d408281b7811e0d1455380c3041201243d9804d045e0324043412796de049c87b40f181e2045413c81b70be909e608286c704f212bc1ff80c3100506de309862d0262423a062c1050d8e042434880c503f10416363855a81e3014c00e86c70f7a43543ca814b02622c0422583c10b4d01ee0db800d020a01ec72080111dea0e1c078407b820a06dc006803f06f238fc03d8011001a1a8c71d43798c6606dc082803f00220de40bd83871df90de677984211de1041631981b7020a0de400686a90c5a0e1c84443798022104a082c633020905ee12c817b0e1104160db800d00221a1c31684850c7e1534006801104660f0410f883b020a43ac2258379084a1a245808a711d091a2682c82591d1d1a1e01f800d0f2a1a1c1c386d08d0f0044322c62d20c518fe8378ea1070e423a242c67d1d1e168c82c41b78c6606da23cc6cf1e1911962a6850c836f1214232803f1dfe3c2c35584791e2a1b2410f85cb13f239041c38ef503f6208441d81b688f30e8489b86c108f1121601f84650c7e1a1c3224345960209241a285c709091a1e00e871310760f0434946458c8a428231fc4650cfa1762249c6c902121a4431f84a688cb1adc344803f08ca124c35186870d3a005c502862d07f2391234ec2210c5a10b478d44939e02016c10f86c913f200845778eb51e0e028c019828505fe2f0a232cefd1e1a016410f85cb1c7e0e1c1248ef309b2124c5e387c508ca226441d8285119e085440b8f108927124c280869c8d6f1a2434dc67d06351a26344803f0d6e1a6c01f8053003a1f1441d83c10cfd169e2d38f668d6f014c00e87c50d6e186435d86d3867a12c41e2842504411b361e0908e8d7720ec1e0907c8d6f014c00e87c911021e54441908f0a2e4162344c03f0cfa1a2234dc0530d351a2600e86b7088a1e5434488408d6f1e54029801d0f922204441854d0d9243cc4fc842504321a3c19e9097096e4162358c62d1e1d1ab631890a48d470fbc502417b896205ea01bc6bb006d1a6e00e869a8d3b18c4789469787422362344c4b10679127631985d88803172c71e41118802044411b416d884a05b21abc4b1093a0d5a343c62d1df10f06119880a81ab10ec5ca8ba90c3203541e046838c321a0a17bc73914ee0bdc13f447183c211c20d8c821107606c447382a681cf0b2c058407780ee039a342c2c90641193e00a8696877b0ef41ec40e7875e095407345218d92148440d45998a9643da293c6c1074244da073c0e700ef17bc03b40e78a4e039a29dc23f14a5149e317864e81cf14ec07385991f61039e07385268b5f004c02b86968a4f16bc7d444bb83fa149c12883f91602185c56740718a9601c2073c0e70976004403b85570d0a3f2402e854b0d0e1c6c7e34687893609747e187b51cbe19e44e58eca8d0b155c02e855700ee039c25d8685002218a47e2871b1f811a1602e849b04ba1ed400886291f8a3974798854b0a3b139400a81ba897701dc2ab867d0a3a12ea33ec3a10c6f1b2489b40e781ce18dc7d280771f0e155c02e8011059602cc20a8f2f1cb60054337c2cb0d8a07740ef81e10462436c5198b6e8c6f039c3e880768b9b1b2416485cd13c5156e2ad8a4a8c47006c2c740e781ce0ebe1d7866e8b3318a47d743af8c5218bc7d740e78c4601dc1d7853b0aae166407384ba8b3316642d7c6291f4d) (ReplayFast.packedGroup 6 0x10142ca84ef02aa0fd4061804d07b2012402580c9154e021c1348131045d066636584ab0642453c27784f5057216140fa808f033220ba1c6c62d06f33f8c0078e68869f102c50b414b9472052a19dcecd00223b7a170c2e11c6e004471d42e1801a003c76742a18c523a120bbc62d2015056e37e8fe682972a847e540fb8c5241d2015c289005501be15089d28057056c0a5807905c2056c0a58079069e05dc0378405005601dc02b801d00f205943de905b06f20cec07d8fe286f3015c00e84570b610cee03c86c702620cea1a7c15b029601e437f433b80ae00742c7862d2009052e0e5814b06f105860b0839482971014365814b02b60cec0ad863102b610140e383a10c5a43240da8a0b069d0de6145815a867718c41c64115822a291213bc2b905860de4045833b04ed0e6613481da85bf08e416f43958e4216941eb41f9880a07e21c7ceef00363d2a17bc46700ed0ab6505807682b7056c144c61b09e107e602b844282b7056c1c78131097610140fc81770d8e0a2417b82ad1d5e0e6472442ad880a0a2417b8131097607e436382ad00ba163c1e58ece85ef04c40bb8ed707963ce2144c131097610140fc81770d8e0bdc1ca805d090e087c14489f8872b04c40bb87d10db90bde09884bb080a07e41ca82f6879703cc1e542f782620f543e882f687ab101445983cb80ee0e7625587dd09b21d521ccc53d1e690e5602e848703621f144f7801b1c7506c610f81b0871f056c098840503f205dc1c78f3d1e8a184c799438f82b604c420281f90d8e01741c7840502b607e409880f3082e0e543098edf0606405a1cad0430bc23b9a1c7cfd31f96188c766419b88fa066a08ac433022902562908094851b0e8414640978b72025a19fc439067d0a1e14384c08157098c055432580c20c921c5c00107950de68a784f686bb185c458409f891e027a182c6c5103101e60d58078833714640cd430380aa151a08ac0fb0229050e0a1876085f7016c2a890f685ef3c6c3148f1e853327ac48a425f871e3be20adc4050d96056c23380770b2a1b2c27d84050296097c17d85e10609097e12f8f4684a3406c314901682b7056c3ee82c3057212ac27a84ef03961fe43658405074a0a641ea846f13862a9c24689c510220c0c30382f704a220b2181c61710b21fdc32486570dc614dc302868c85ef1f7416182b9095613bc0e587f90d960bdc3268537052e12f214cc4ab09ea13bc1ec8b0107e6023c3fc839c82b7056c3ee82c3057212ac27a84ef03961fe4365840507aa11bc246830305860ae414c430385ee19341b9853682b712ac27a84ef0ff20f6458083f302b50a6630b86490a6e0a645e5412181f6048217dd04b036a3ba2156c01b0aa9056e0ad808e85132964726425f8c523d220adc15b073107ee34f84a8836b0c244524121948a04563b084f513862a9c237848d02420bea050c00d0da501ee14288bb00ed01e603c80a1055a01ea050c07900f6019489580a0817f071c3198730814318cc03d80a100220c0a050c0a1017e01ec01f81150512191208ac1150c6639fa08ac9cb00f102fe050807b007e02fc319825f0bfa017445d82850c5a0fc441090890cfa07ec85940bf822a02fc03d805d03ca005c33388ba822b0d74319807b00f2045439d88bb053e0de44e58cf11d2233cc0da8e8c86f322ec14887b30d9201940ab837184da03960ea80e486bb01e401f863313963a2212fce971d16017433e88bb1d3a0a1410f825e851322ec142805d08fd0446032815706e9028603d807911761b240328a0f02ae044405d85610ad609b455b8081011e02842488a2a80f718cc03c89cb00f22bdc03d85d8817f18cc01f807913961e5203dc0bf0c6601ea06fcf5115de3d5203dc011007e01dc03c80df1396003403d835c81bf272c4eb9052817f00fc03b807905120dc41bc854d0d920e2c0128017004202fc06f84210ba902fe05f87e904aa05447418aef1d0d0e2e36480590d9e18b483782550a0d0de6144867d0c5a18cc364887520b10dc61bc863306e10a2601f807700f20e2c31986c9072a0fec01083ff139618cc24d8f5b0c62175c10f8f610512127a1ffc017017e272c74685151d1a3a4457785ad1d250fee02c86cf0c5a272c84743958cfa0e2c1ca801707f600842ea43fb8cfa02fc3f443958d9201643e489f90442226410c8425094218b43479096871718cc1c583798d920de400b80210b6a02fc368438b8cfa1e5205fc6c902121a442538209017e011a06fc059072a0e2c3b0844b01be103c00b80211102394472987cb0ce50e2e02c838b004218b4367906e87173d441c58e4c872b0164316908f1d1e0e2e00b86ce86f30164367867e86e31b24328867d1476414a153c0e3088a0a9a181c62d11664162153c3fb018d06be46b807683471eec8444079834600fc03c8077035e003400888d7062a0b541538e3a835f00fc03c807703460c0c45d8285001a0044001837104660de41c583c1043e06bc41d81e121d618b4319839514e22e9421286a70b210e56344842515e6283a1c5c62d0c6618fa1bcc8bb050a08cc006801100060de40d781e10c5a0c6c1a28e8486f300441c5437183461b2443a867d06bb004418dc62d0c664162181c00d002218b4319906320fe0b8e1c38e98854f283c24982538afe15ac50d41b5896e06d20dbc42b05c5))))) (q (q (q (ReplayFast.packedGroup 6 0x13c03d803f0e6a1dec2a5845700e218a42f8874b21d60b240d8874520ba045420a82a6813b426c8428f6300aa006c29187b90bc21c4c4408d431f6620ec170407b8bde09541f3804f007e04e412a807b018603ec2a586290b5e3a1203dd07320ca41e433d8e86809f013c2e6807b013a414c82c90551e9a015c22b801b065a1ee438a87c900ee350c41d888105c1027636481230cfa01542e6809d1e9e39347a880e701bd027600d846f0e2a1ef40d8906f0bc201dc030822280f7173436483fd10ea050c04e908920f63d6484382390bc201ec13c409d8b9a02747ab845f03ee0cca04ec277013a0b44847409d803608e418186e70bc23a3417f807700c202720a1c5cd0d9217bc0a14277a0fe0c0c83e41f78ed601da083c01b00aa1f1408390a3036242ca083c3030bc24282027c65507461b2431b8a3b0b9a013c82b905906063d32027c3a30c6e195442c83db051a0bc4027827703ee076c586864d07ee041a0acc05702b10a9e1538076875312c429240978436025a111d05b04450566228801f0f920ea40ac44918c5618bc753448f8612153c26a439d899a149204bc0970739095e8058ed904ae39a2246c2e100ed121644c886d0b750846029821088f70d5c58242d189060b4223cc0c104c2207a153c06102ae0a9a168c21f00aa06c44f488010e2a3a4c1688e4e88df0154740906320c2200411c821f144d057e0af808a88c7014c301409d8026015c3de905b0cf2115c29c809c88bf393c28d8f5c88873c0c3148f06887704c40158742886f2bdc15c44358f9e427a208c62f0821102e205878a882f00ac20b4433802a1b3a199cf571ec2120c7ad42b98666453c364853b06420ae43d9808a882318ac85f44078c560ffe317907285d30ba41e6c3cd06590f7626490f2829f27f40a783188667272c1ff8791047e01dc20385ef016a354430886850642142415c82c30f360ccc219907a8667354418485510822255c13a831706660f72219d0a3214a3d943c484e912ed101e2f783f321190ffe4e585ef047e1e4405a8407082e0ffc03b84330a9e17bc1848d510f1618444ab84110d0a0c8413a8359062e0ccc34544338c5e153c00885ef009a22a46a886110d0a1ca21ffc5ef0e6a17bc1ff4407939608fc3c880b50bde275c40a83990bde354430886850a12101c2718972885717bc1f9441f9d1e0fc63148e9287330fc482c423f80ca282c0ab861104da0c841b982b9011608fc1cc80bc882f0d1c3b64043865a282402144139126435424a44119aa2017c05d895700fe0dbc1ca440b8c5e1f32203c62f1ea9100e31590a287eb18ac1fa40478176011a1ffc62f0f9d0fee314908887e718ac1f943f58c5e3de21f9c62f216d0fc6314905c87d71b2419040c588ae03121f4c51b1cd9050e1f78a3b148a1d8438185c702862c8a1edc3a10ab10f662a78309121d0f5e00986e687ab152c32743cb868e0eb21e4c7931fd10b9601182e4868f18ac1a343b79022224408d439d86122f1c477409d8fc602721cac333062d0d1e3178633201217bc7ea43458746194c30a888c8447435443d822285c3018411142d98a9615da08ec06302390af6266861922050aae42682ab08ed09a6031826885570a1439286d681e30af407842a185520892149c2cd121909a621d84cd05b2107a057c0af010103ae0758eac84af152c2d7422380ba17c422b82390fca15f20ffcf170c523c620fec8b30aad07ee3ea90a883eb18a485141cb87420ab20ccc1490b6d06464e5813882c30924280866c82ab00ac2099012827307f41a24123874244dc25d4121874204e208ac3090aa207ec15541058722090a078c29304fd037606e847a81d718a475440d38e32064488d404d80ba01642ab404183fe0702015c9cb007e00ac02081f30099010602080d302420102069c43307d60f6c88d84630245010602086cb09560f2427a804f011e0d1c525404f88be2802025c56f00d2088a020c51f116600ac03b80411ff23b4c79b855f02ca006c7ef86cb09560c841ce84d9055206fc07587f321aa08e43388ffd0f6604140cc404180ee00ac02080d3009e012c03b85d3002214d443680f1022a13ec855862d20690456365816081e301e40e5903481a7010401586fb0cd9010601583c70fa212ac0208f130a924194008839c808300ac02084ab0d960c8415484d90056030c008865d005d030e3149062810f0c245b7404f8d623b8a026c1cb0cd9012e2019062808318a4787402f8c523da2016cf0f0c523c4a015c115051200b4020802b0396052c0178011001a170a017c63102b500b602086cb0056000420281cb09560c8401681bf0d0a119c26c82a905c201dc1a7816501d61fcc82d802f00930a84743402f80060004006802f06f2115c04c40418082119c50980f103961b2c2ca84ef09ea01244088a4b02aa023a024c6cb0b2a13d4024840508ce15e44e18b0080831b2c25584f509de01240208a4b086a023a020c6cb06420b0c25584f508ce10144e28b39076e166c1f489c301a60a5c1ec80410b0a095c043404988ce284c07881cb0f6604140cc804f09de13d404783f5009a0a6c2338a1301e2072c3d981050332013c27a84ef011e0fd402680c3009203340258810809f072c39084c5009e05561fa80c3009a0334024404b8aca1ecc082819908ce284c07881cb0d96) (ReplayFast.packedGroup 6 0x2d2067c01b00561bec3c380b581b60044015856d03ce10c432a8843076e014425880750a150276015873c809f0064015804f013a02ce3e89082813b00642f7802b04d24172049c1470772033c214404f803200ac37d804e80e3015400d87c510761604374844b167e4252016c02b0df6176c20540198bde00b400c81fe80930044367402d805a007c00c803f0092004420180570cde0fca017c0c1103d00b600c803f00920044017802d2116097c00d907b00ae19ba016c5ef007e00640178071013a015c049804900223dc485b90bb0592279c22b87a1046227a425480c3043200b204ecf6502a24292049c019005e00fc02480110b9a024c845907b1eb21dac84485e100ed024e017801900e217342f78f7080e3012400c802f007e004403881cb0bc217bc85b40718bde4292017c01907f6012401f801900e207d4243870d005e1afc30e880f035209da017c03f003200bc03881f50df6034c1d080930c523dbc16489e716060afc505836f02ce0d9c1a98077016a09ec184855101920372049c0190c5242e2038c01907f60e84038802f003200fc0248011055a06d42f090b880e3006401f81f4805f006401f8049005e091c03885cd090e19f47b640718b9a3d92017c01907f6012400c803f0396004433e8106803301c400c802f0c5e1cac059862b1d7501c60388019005e0124008802309c618bc049805d0f9222645c185ef1e51024e024801900e218bc011802f00ba18ac07d8f22805b0c9403b4019805e00640498eb50166110a00cc049007e00bc0498019074217bc0168ebf1e520b2412e8a0b1e4e05d403b402d807e00bc049802d00ba00fc01780190092024c01680110dd61c6c3148f2104ba3aea016cefd1d6e054401640938bde00bc01f801900920044016805d01263c1c0c880de812700bc3d68049007e00bc016805d00220e84156854d0c5214740618e44803317bc364802f007e012401680931e0e121c00c8f1e812700bc3d68483005e1b2402486291e3600663ea86510032203a038c02f007e17bc016402f8092004401781590bde00bc1e3804f807e102a017c5ef009200fc0178093022a01c40278f61213e4264164845704720c8425486110559013e024803f005e024c08a80710022013c35f832105923df47bc867b01863952027c0570022027425b871b009e3df400982c9082a03aa04ecf7b21964314164867b082a3aaa038c0570022006c3378011013a427c0389098813b006c00880570f72350c38a883b0a46220434c809d219104562f78049007e00bc049811502723d8484c89e313c20bfc03b854d0aed04e608a84870b9a19f47ba41158d92015c008801b0d9e045407dc01101f5045600d80570f72350c38a883b0a46220408a809d2131045600d80570f72350c38a883b0a4621b4440889903d604e404ec01b0bc21232049c02f009200fc04e8115051a0e842f790b11ed60b2419086bf012605d41564115813a06c4362801b013a015400881150363004484190b10742158c156409d813a050e2e685ef1ed5027636480550022006c29186cf113221b446a8143013a024a0a1c0110d9e12dc5dc88cf07a60ecc251804f09be136c23e85831bc213b442e409d8bde07ec84140938bde42ba017c62f005d01ee25b804f80221f24242402f8df6012401f804f013a00bc03b88b30e7e01840d8402f809200fc027809d00aa1bec008802f0e7e0b24314909b00f605d412e81de805f00fc024801101261afc19082c9005d027602a86fb0022036c00d84e50b5218e431481db00ee22cc04e854b0815013e37d803f0092013c0a189e111661cfa0a1c04f0df601dc0a180110b9a00be0c8802e809f1b2402a8011003618e43678539141e013a146cf570166420a017c02f0a9a18a42d78e5284ef18a47b7425f9eb202cc84542478b9a3d6207dc2cb229a03ec42841f794163ee20efc0131ebe3a44164841483bb17bc84f4115859604520edc5630cba0a8486340e781ce0d147ad41b185921e840ef824706b60b5a0bac4b70612104c4fe409380aa0044314817508c612dc41e8013107606c4184854f0ce2024c40241b181863aa20bac0551eee431c164807b082a004c75241438b9a1cfa09cd0bf0faa4312027c0550b7a139431483eb055219747d78fc10faa3ef2024c5ef0092101c024804f07fa17bc006849082470a1417f80e6809f013c2158048822b0d2c14180fb850a02c2073c21f1785013e2f7804e81630bfc058404f80920f1c027862f0e5a1f3423281ae809f01241e3804f0e5a0e7c30c832301ce186419183c700aa227441d8411086a087c18c806d075d039e329843910b205d41e2833f0c821acc0ee81db0586091a027c62f0093013c02480e70bde0e62073c00d07fa3a2c1fe8e3d0c323a3c07386c5059615c41a582831d220a1417f857d107620cc40488ad01f63a5423b82ab0e4a1da436c83a91d1903ee0598e4f0ed61fac03b8e890a9a1a92073c3fd07e1012612a804f001a030c2f78048818700fc09c404f809e030c2f7844281bf3ca478983d51c8d030e02782550bde097a058cb6f21b608c4238407b8612153c3e281bb11da1992027c07b009e422431485ef2115013e2f7804f00f600fc39a80c32132416483f83fd00ae152c20f863b1eba0b2405881df0f42423c123816706b609ec06685248187)) (q (ReplayFast.packedGroup 6 0x1202067c31b0113022406a8079019d035606a808881c708d438740d58d920352044c089005618642f1874c81630094010878c811b0bfc1ab40898162023404440b18162047404440dd8c661dd2058c633016209542ec40b18112033c4eb85250962038c1f78445074e235c03b862d0d12426c7818017001a0842044c0b10356022407340b18702190c12a80cf0c6618b40749089073e354407580dd212a02c483e40eb84b210941cf8d51043e03ac77e908521020f043b4866281d705ec0d740e993ae18b43198255211218cc30c8255019e03a4746907d002e003436981ae81d318cc067821f01d23bf42cf8e8881d3033c10f863300ba1004067821f0c5a18cc1e08833103a295c74740e784aa18cc3b740df8c6218cc84940d58536035206ec05d00aa3c32069c54b21e5022604480d3019d03563a9828081a709541cf8d510c9618c40ce406f85360c4403740cf84aa026e0e383ca8113022404d802c818b18c4319909e8137192c062823300aa189c00e8089053600a458d81c503c208643188213106a20940e982a904fe09ec30682ff00de035418890b1215e42942ab854f0135032e0e0820106490316319823300aa189c00e829b038a239410c81e10c62084c41a883b104a074c154827b21d6192c14d806f0622031485d908b05323eea062c8c91f920efc7d840c380be0dd205ac019067501be037822c813b1ae4078409580e23f4203ac437003101be102806e80e30ae400c4057834221c2016c02d00320aca016c02d00e200642d5402d80ae0d1c00c802d1f9a025403a8fcf0caa1a5a03acfcd00ea3f2c2028fcd0faa1f5c7e982ff062a120c21680771fb215340a887810ad102560168019013a00b41a3801900ae3f5c04a8fcb080a00647e688b300ee145433e8fd280af00b400c8057013a3f6c2a587d705fe15dc7ea4057805a006402b809d807e3f3a04ac02d00320d1c12a8fcc80af00b400c8fd700aa3f6c1a38fcd0a963f542f8887d21fa0efc09b84b71f9500b6016809500ae00fc29087d50fae0bfc18a80770c5a3fe47f19005220e43b428b4095812a18b401f8ff8812b015c04e8095080a1f5c17f80b50bba10840308076816b0f2416c8378812b163441d87d705fe441a03ac6bf1166025202bc34700ea00fc31a86ff00ae095401f8151016a01dc06184210719030e00e80c50ff60cf205ac31505aa094c5074057868e006402b83ac8163152c1f6409b8692441a02bc09b0c5a02c402b81771fc6401c25b871b1172096c1bc40b388420ab2058c09b013b015c31683bf2015026e1a380190c5a0eb47fc806380c61772049c2a904f501d600c83ac80e300ac016c3cb003317bc01685ef0032105a016c01906fa00641a3876d018600641a3876d116600643858019007e01dc01680710b9a01d47fc837904ad01d6314809280e3006401f807700a600b40388e691e7640247fc83790a9a1472038c077012601d415483210d92204c03881bf069e0f641e4407180a618ec03840939ff6056c1f4407580ea06fc1a78fdf09ca108a03ac74900e33cdc28d8e48805b00641a382550ed9006600c87d1005a0064034c37f0056110a016c0190fa20064034802d0ff20fd2034c0190fa200642338071002201a4016801f003201dc5e385f9110201d426c84e9023642ac29c84510d0101d602a8011003e1ee48af8bc710da059432e80e905520b6c3ff80e1050a0bfc86b85430226087429c8587102212c41d883e307c220fa038c019005a18ac317868320e501a602a80db005a007c00c802b00d2004405a801100e21364274811b108614e43158fc3064e4322038c01100aa007c0158071075e1b2c32e82a90ffe03842568285062e436c1ad83b480e3015406d801f005615b421886550f0a12c403a841a80d300b400c862b057a0ffa025c7ff02460382016c01900d20274034804b005a101400c809305ed01a600c802b013600b4025801900e2004401584050c52426c0da82f6809f22d4034857e809701c40088019005a10140798a1300ee02c402787d1005610140798077229e42642e48f6100960b24009865b1d25013e8a7805700360594389883b009e051c165828501c2436c17f81e103b208c41af40b18056026c00880570d96006c2c7843a813b1f4404e4071803201c4058802b0fa24172058c6830031024e01580930bde4262049c1650036024c2a882de812700ac0ee4071803200ac31490590d9600ac24d81a280d3159c50d404b8472115c02b81270095013e01590990b92012e365845704720b7c0a6853905fe2044065875f0eca1bb43288426805b0064015804f005a012c0348787051901a60158071016215bc03487f901263d82058c07100aa0044015809d027a051c7b18f2d050a0c24073409d80561fe47b0409b8ff21cf2038c7f90139012e00c802b013602cc04d80db005a013c0088019005601c42b7804b00d2204432984b101261e148498055083a087c067409381262042038c02b00360154038814705960a1405880e080e342640388fb0813700b4027801900561bec20586fb0036036c008802b00aa026c05ac56f00d220443c284970839026e02a801b0c52426c7d786690612087c04d854280e30c0c038402d809e006405a802d0bb6050a067c42506c902d6079802b0036033c05a908300ee014c07d40b58fa2) (ReplayFast.packedGroup 6 0x27ea067c6110066016c14083a50042004427f862f053e4132026c3a3016a01dc308828105060e9401083a11f9e013401980ce809b0e94010839f0746404400883a1203e0bac15480091062138c32e800701760134062c36106c6029a026c3a107460e94010901f1062008c1cf901100220a1441381a5009a043c86d40b5802e02d41d183a500420e8405bc783203d02d61d280210c22183c05a8017000e0154016839f0742002405b9013201e114406290150c5e087c80d80e30d0221f444090fd0f96085417f8033056a3cf2071c5390a96407418a81d7020103163088009005d02de1d280210c2202d400b8007005a0e8400480b7018a00bc81140df88ae4092062c42d043e12fc81240b7816a00b400883a50042005c0038159074a008405a8017000e00b402a8009016d030e34a821f173e21da05bc01f00221ef4111903a816b02d41d08009074602ec87080a70b9e02dc06280b5001202ec053818521c2055c1c8839f00120e8c0a280c3017a165c24481d50891031605a80090176029c0c28611018a0a043e9808b02ba0cdc09340c5816a002405d80a721c2173c1d083a3016f04cc061848908d102d630883a5004202d40828611016a0e9401084790482022c186815d056e049a05ac36101bd008630581f100e1006e00d8021000f02dc76f83011dc602d405b80071dbd02d605a8340816f09541a040b582f2031405a8eef01c63b9425b83a1041a0eac77340b581c63b942a588371dce02d4079802c816b0e840088a0b01c63b940fc871a800f05e41a084b9074e02d435f81510c7a001c05b8ee2816b00a405a400781c63b940038eef00ba19d2003c6511dce197c21f8006816f0d1430b87d7053e0c8c05b406980d21f44071802b0639031606282e681c700ac1a040d3a0421e8c81340cfa06a18bc80f40c583e6006205fc3830576043407c888701e902ce0088146813701542a24093803e006c79f40878e661ae4097824304ce02ac1e1407f8c56407a031c447201d015e314904c80770094812862f209100963158746802f01fc012809b019e018c01d828b0466015400681e5002e200423f8b6f10520a1417f809303a500ee362800d03ca005c01d80550466200405f847e80770f1c31686c50076003400b80791e4a3c3c1a28f1b043e09944598ec8807700340f2801700f2017406285cb0f921ee47928d2f1a56086c44c88810fb2063c2cc80d31706162428885b3033611d402b803a80c7033c03f809b004a018c075828b00aa18b43188b010896092426c807921921ff401f90aa80c7033c03f862d01360094031801100f201bc05980e3003a0154119803f074242b404382ac81c700fc78740b38022054403c83a100de101402e80e3003a08cc2408b6f043a086c17f8aed050a436c0f180b300ba3aa46818cff0cea16641838473096a12cc22684550bcd038e79286af1d75018e012809b019e18b403c80e300c60b8c83140e38c5a038c1d0806f080a01741df80b31d09038e754838720e9033e03f862d013600940158f170cd61b140678e9f0bbe42cc1a280c52145033e012802b0c5a01fc78b8055003a038c04d807921720e841c390690022021c0fb40c58466017400681e5002e11fc38980bf96de0a1441482ff04fa074a03fc9cb0049017e05d805f0aa20c2403f409b804a01bc027c9cb0059009601f80bf019e18cc04d804f00ba009435f801100f201bc112829f0fae0d6417f814d0962056c0e781d106f6059c1dd813700ee040c06280e52129056e3168079031e426a0a6cbad072a0362027c0cf0c66053404d4025817e18b4027815b093a425c0e881cf003a0174318801100f200940b386110d8a35447834025896e01bc25088cf026e01dc26c8103004a0a4c06241679126223c86a881d0366085a0adc05d0c5a18c403c814d212e00443e4886d11321f1446988cf177212dc289813702d228dc1c48df90a8206da0a6c49d009f013c01a874c809f0e940278d510161013e05f862d002201e4037805d0f8a20ec7ae909b15ee3c0c88381b505fe01dc02780e0813701bc04d41479aa200b209ec02f02ae2ed404080c10279043e0f08142805f00bc148810f01a1050e0088a2b02d611b2072c05f0d8a055c13680e4805f0dcc0ab826d01160754017407f80fe0524096830b100e086443e83dc827b08bc0cf860081cb0c141b9815701c904e61ef827110b104be1b08368808306f40208242824f017c22d411b8d8229e208ac54d025d009601280211ec5040e012801d1e1103ee30d85d1051e17fa074c08b037a010206fc311050501be144806e81bb114422b905880df00fc014861b00dd03563058a0a80df03c4074829b04160714081821900de1ab43188633217642d4845842d01f622cc7dd406f81e20a6c08181c50432082c06a806f0c6218cc865909d2182272c2168f2701a643b4516406f80ba0a6c081820b0c6201bc2a5883701be0ddc751800f0e3501be318829b020603c486188370a2a14e47e4806f1169035614d81c50432082c31880dd0fde272c74d80d51e25041e1528229038903a607480f38536040a074c0f30c6618c4074805d01120a6c10581c520d641c483b905d0432152c26a830911663ea207dc3090aa20ac2079c08901e218b483a40f18c36083a075c6310f5503a6044864481cf06f40e040d5801e))) (q (q (ReplayFast.packedGroup 6 0x954813405380a6001c03fc62b1396409a03dc5dd0071014e029903d00bf00ac01c4053a09e00fc01b854b0c5215dc82682ff03d9014673d862b06ee409a01cc62b204d00de01c80b700a602dc01b807b206500de05b80371f9e017c2ab8051010a026202fc8b3016d00de01b901100be0ddc05b405f80fe40cc0d58e750f06003c80f89cb00bd01fe01c807b016d01460158051205901ee03d8fcf0536021c13f87b1050101ee01b90110cda05447a0807b00a207f203dc0372022179403f807a813305c47a040918c22282a042c5e5002217a404e80850f061f2480f886d07420a7c29981ab027208ea042c78300fe407a03ec009141500e601c902c80a301f435f83a10022021481a81511e820244010800700360144108902f0dca40da048c085206a12c4115807c810b058437d807d1e82021425887d7044a0a8c2044085802229b444c8021010901f6819816100fa3d02028c0110d9e014400f407d816e00dc80880110a7e14d403e40878d8a19b2042c535000d020e310820a80ff015403ec9cb000d017e0038fcf0026234410c809b2061014e12a9010808301840ab829b01aa070c06881c505f206f4188813f04f500e6818802b00fd00ce0518123006500de818862b04aa407a010c0091aa1007e00580098c16007c101801f00de0e9401083a1074600e402f850900fa0024003824b07420e8c0238966801302ec02080c500120d6c0294009817601041d08039003e01bc00483a321c2029c0c680370bf611a202fc01f001207ba022c00707420e8c12583a10746011c4a440418c16021400f40398c16007c0428041003e01bc1d28021004e0d0c01c80830302062c1b1836b00be001c06d83a507420e8c54d80ef0726143c294804712d625b44a889130e020112041c2c50cb5014e3088282807302ec0c480c501fa00e429580f48083020c05d801f0c16002402080a703120212020c3a30742020c04383290176007c1d2802100a6010406280fd02a6081c51540418c16007c1d280210081021e05d860b003e002487080a906ce021608380e881070e841d1824b074a0084305801f048a01bc003804712921bec06d81ab004e081c0738943059e093c0f4895102fa20aa02fc10901ed014e1d0800907460d9c04f80a50b9e02440ca846a809b00245d0403781760e9401086110742002430783a321c2029c19485cf08d214142448111006e064c279857500fa1d9433b8972808f011c06f901e808f11642289030807b09141d083a30496001c1cf9011023203744a44039874a0e8400480a901fa171c2814037874a18441d080090176209c05380c5032600f200fc017074602d403b83a500420e7c1d08037007200b40038053008e02fc00f804d2022407c00884ff206618bc1a89034809b0e8c05a8077006e00e401683a50042001c02380bf003e0bfc1cf83a10a9a013480784510a1a18bc2a9901b02c60b3432d404d803e014c17f83a500420e84008846500be109421690230c22002408486910099017e2a6840d00d621f42588807033204b200fc3a500420e7c1d0860b00120e8c80990210022007a026c1d501060214060815e803f40b4228801f00a614343e4867711020c3c18982af015a022c2129039087a07548a44047800e014c17f83a5073e0e8400483a31062024c0b2804720264084816801108a20b9408987b9110205246a182af01321094057404787460e841cf82ff106202dc2a6832b0a8600448074039806e0bfc1d180b500ee0e94010839f0742002402683850722033c01c82750156011c02f826108da049c0848425029220c416980870192016c2a6855d08190326808901f206613ac0088fce81570e441c280bb001202ac13181a715b20424053846d0b9e08dc0e480d6807300dc026861104fe08241c880bb07460e8400480471456032401c90e1014e173c2458468819f00dc0268391070a02d41d28021073e18441d19013205a02540088209008e28ac06783df04fe0a14064821903aa2db421690388193032409340cf874a00841d1902d074240841cf9013070a011c51583df00be0984236903b084a113c5b9405f817600242c58826809b1844026827f00be0bbc176804680bf0d640b9808b0662049a026c0bb00120cbc026839706aa022a026c2f505e6011a01bc3a3016a01dc1d280210c220a0c14082eb006e025402680070176031402f808b066e0ce4093405f874a008402680070c220a0c05d80c5074640b402d83a120420e7c809828105d6002402f9041092620c441380ab004606940a1404d874a00841cf901300220e8c81683a12042114400f805b0c220a0414283a50042002430783a308c2143486b88810a7219dc10c82af050e10940608082806f1844140828505060e8c05a8077074a00841cf83a10012013402d854d019e20c406980e3201e004401b8007003604ac110816d21ad00de17580bb018a00dc41340c580120312071c0d3074a00840678831074602d403b804d073e18ac3ef901681a70e9401083a1068e3f32067c3a3016a01dc02683a500420e8401980cf0f863f32067c033074a00841d080cf0eed00de1cf83a500420e84807801100b60a141d18231034a11b402f8279084a40ac811803701a5033e3088283058a00cc14082eb074a00841cf80cf203604a42258451000e43840d284e10992) (ReplayFast.packedGroup 6 0xb74228800700a6020c011400b863e01da002c001201e00e4810400380060024002803f00ed0016001801901120144000800313ae00b400c8089000e001481d862b04aa4082002c6190d4605ec08b80a10009000e0f9864b04aa007a000c01d01c21ffc35e86830062007407083130d9612b407d8033004200fc0008031000600dc00e82d500ee0d1c3ff8285001600ac02380250c56030c8214033801600040188003007e00dc00e80e106261b2c256805d01f60d1c0a5804b09f100c6005803f0cae1b2c51d800b007e195c3658001074a29e43198001068e002c01f80370c56410c3099016803b00fc000863300821a0c000842f008200dc000801d068e002c30984f8803b186c02085d1052a03ec1638030800300040f98032800300ac000801720490006015801f002e00ac01a8f3f0016408c361849b063e013457b8069003a015418180490f760002005c0650fa2005c0058345006d002e00b80650fa2002c0d58405006a017409880150df61b2c09a800900c201dc02d83090aa23d1c80b801113f22dbc17d81b5012d002e032800b01060d1a00cc9d70031016e315800b802e019c0198067074a00ac365813500b602cc01880351e7e04c48158af7007e0024034800b036a3e42033c62109e101960158041003d018601583a51aa2007202fc053002200b202dc02b002e403a00ec01d0162001a012c017004a405202bc00900ed014e010814a8087153402189df079e25fa021c3d1079900e602980370a2a00348114023885a008473b40158046407401c80150de6054482840158056410400a84b1096e004c35f863d053e1f5c0a682fd0de9005600a80571cfa003c02880150056410402180091f3d015e0159041160201f401f837708963e7c01b8fdb00220cb2023c0470371007600e809280670e946a880188047095401c40159e960e3c00a80211cf900162638e72800701bc03c8346800319640018029000a000480940038046404c000803d0046404c00980f1203a0a6c00187690612153c1b684dd11da202444b847a80033f2c000803c804b000480980238056018a002c0ff099e0d7414f80b901b100060028013004a3cf4011800100bd0096031815104a1008e12880571ce20014009805f0046016c80740058936016410f802500c2407436486cf04a2015c0198e711e7a0014011900e80c3016424740258356052c012806280bf016410f81ab0d7e1b3c0a580210fae001c17f8165042a20ec404811500a1001680980051e7a017c7c78025807e108401b4005800a00040d58033007e00dc1fc8249077a009202fc02300360484807405b8cb2197a02bc6c5007e00dc02e803308663cf201ec0091f1d009680d848320390036006802501e63f32012c03700123e442a6805b004a403c00984a1112621ec207888f115a218c40e8067084a12dc32c8da704764094535804707be00f42298ee109ce0c2473983e5036d00f602e90d510f60d7c350840e801b1ddc38b8fcd00123e4400683511e7e005401e801a804b0e7481080091f221494258811d006e15342518893073e009422e90d520560c2433886472049003601f803700be403c02b800d0b4639ca02fc54d00b600443e488990942409c00887c1100e05a40dd87d7053e023202bc11d0c3e1b4c01b405380123e42026c09500563f32022c1f300e101060f98074804b40941068024807b0084739403b885a047c574877080731d5c81540318056007a017cf4302a2189200fc74d00750026004803900da002e00b803680130244005800901a2055c030837304da09fc177808a8017119c048840500122eb4029859d084a0e441c284b11176005c01c804102ae0184895800b003e052c022804d0a7215cc2f6844903aa02f4003805500d600f2004c15700c20a4414b809104da022c029838508ce017c202815700c200242f985fb0bd6042c0178197017a089c46b8448805f17ac2f981870061002602f80cd02ae018402b8141001200840bf82c080130a4414f805f019a101402b8a0f00c2055c0a088b511ae0e1420c800900fa060c005816f0c1606b419a834d053a1ce2004c06102ae050445a82c10852002409d802f0b25015e46b840500be119c02b85c50afe09d42df85ed0b2e03340ab8061089200bc07e82c080af165c047857302de110402b82d480bf119c0e6806500fa017a032c297052201040ab80610b3a02445da805304da0754117405f839a0a5c148840502ae018402f88d701220dc414f82970522055c030809109ae09b42fd808b0892014a02fc1cd053e017c46b84d680bf10140e682970522055c03085fb09a214bc29680c70122112413681d50116207c13782730c99015e066815704ea22d42bf85970b8a03b42248a1b0bf60084160405382ae0184040826b1769011613f80d105de2eb42988281008201840768feb0012008409d813d005e164c11e4039808208fc00c40278dee0bfc3304013a08e009c7eb80451cf600343159027074200e403f800700260f5c04d8309043e413c31b9044808b0114028c03f006d011602f903d0c56409c21080399f3600e400382450472011450540399f36019403d402780a6009c01b86550746046c02b402780fe014401c8053005640f401390450a4e015a013c007010a4064007851b1f36009c21684bf0432186c06540858c56)) (q (ReplayFast.packedGroup 3 0x5433e86c9009240e2006c31f0c360a6c0e28219041e005401480130016003400484b7029e17da006c001207618a418f903e8017005c001803d0006005c80b8003000a055400b803f006e18a480d831f084205440a58e7100e63cf2002c003007e005c00282250fae049417f800b201e3f340009021006e00240068f91204615343ac400b8002000c00b80050fae0894092803f003e00dc1a88063001e004431580090016010c81d400f800200dc04a802d1e66014c004839b00150016001801700c60004001803f002e004c002862b003e40ec0098037001e0024005400f896e0e2c00182e9094a1284007889310f6) (q (ReplayFast.packedGroup 2 0x174001805f0076093447680070022005433a871b0962004c14f87d70c3a009a003c0370006002c02f80050012272c03b80070b5e108473b4019806e153402b4011806e0e8400486e500ee15ec009400f8002003c0048f94801f00144e580510002003404a80030016017c002802f0002001c02c801b036a) (ReplayFast.packedGroup 1 0x2011400b8005001a013c01f803700ba003c001800b001a017c00280070d921afc00a871b0025001e002800b001a003c01f8019006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33234 : (runProg 6 (evenMask 217) (s33234,get4 s33234 0) p33234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,Z7550,(R u1 Z3 1)⟩,⟨(R u116 Z1028 116),Z4946,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1864 116),Z5555,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2484 112),Z6612,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u70 (R Z295 u66 66) 70),Z3670,Z7773,(R u70 (R Z295 u66 66) 70)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5060,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2045 48),Z5787,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2778,Z6840,Z2778,Z2778⟩⟩,⟨⟨(R Z586 u10 10),Z3881,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u21 Z1474 21),Z5211,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2235,(R Z6014 u119 119),Z2235,Z2235⟩,⟨Z3006,Z7140,Z3006,Z3006⟩⟩,⟨⟨Z762,Z4732,Z762,Z762⟩,⟨(R u96 Z1643 96),Z5358,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z6342,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3207,Z7401,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z7598,(R u1 Z102 1)⟩,⟨(R u21 Z1104 21),Z4976,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1922,Z5603,Z1922,Z1922⟩,⟨(R u113 Z2555 113),Z6686,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z336,Z3716,Z7798,Z336⟩,⟨(R u74 Z1347 74),Z5080,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5815,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z2806 51),(R Z6874 u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,⟨(R u32 Z1523 32),Z5253,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6132,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3050 u115 115),(R Z7167 u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4814,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5394,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),Z6398,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3262 u119 119),Z7444,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z3530,Z7617,Z185⟩,⟨(R Z1195 u85 85),Z5001,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u70 Z1963 70),Z5692,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u116 Z2673 116),Z6741,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u70 Z391 70),Z3826,Z7846,(R u70 Z391 70)⟩,⟨Z1395,Z5140,Z1395,Z1395⟩,⟨(R Z2162 u10 10),Z5858,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2930 113),Z7068,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z666 u73 73),Z4280,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),Z5272,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2306,Z6262,Z2306,Z2306⟩,⟨Z3115,Z7324,Z3115,Z3115⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4904,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1761 u66 66),Z5470,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2429 112),Z6442,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3323,(R Z7483 u119 119),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3620,Z7743,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1229 96),Z5030,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z5733,Z2010,Z2010⟩,⟨Z2754,Z6793,Z2754,Z2754⟩⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,⟨(R u32 Z1425 32),Z5183,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z5966,Z2203,Z2203⟩,⟨Z2983,Z7098,Z2983,Z2983⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4600,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u96 Z1603 96),Z5308,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2331,Z6310,Z2331,Z2331⟩,⟨Z3155,Z7368,Z3155,Z3155⟩⟩,⟨⟨Z989,Z4930,Z989,Z989⟩,⟨Z1820,Z5511,Z1820,Z1820⟩,⟨(R u48 Z2466 48),Z6569,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3388,Z7524,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3447,(R Z7562 u119 119),(R u65 Z30 65)⟩,⟨(R u116 Z1034 116),Z4950,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5562,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2508 113),Z6622,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3679,(R Z7778 u119 119),Z300⟩,⟨(R (R Z1328 u10 10) u25 25),Z5064,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2058 112),Z5795,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2782,Z6848,Z2782,Z2782⟩⟩,⟨⟨(R u74 Z593 74),Z4044,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1486 21),Z5223,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2239,Z6020,Z2239,Z2239⟩,⟨(R u51 Z3019 51),Z7144,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z767,Z4753,Z767,Z767⟩,⟨(R u96 Z1647 96),Z5365,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),Z6362,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3222,(R Z7407 u119 119),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z146,Z3505,Z7603,Z146⟩,⟨(R u70 Z1138 70),Z4981,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1927,Z5624,Z1927,Z1927⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6698 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3758,Z7810,(R Z348 u67 67)⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨(R Z2131 u73 73),Z5831,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2843,(R Z6880 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R Z639 u9 9),Z4172,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1533 32),Z5260,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z6152,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3068,Z7172,Z3068,Z3068⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4854,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5414,Z1723,Z1723⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7451,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3543,(R Z7628 u119 119),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1199 u119 119),Z5007,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1971,Z5706,Z1971,Z1971⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6765,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3830,(R Z7851 u119 119),(R u74 Z497 74)⟩,⟨(R u89 Z1400 89),Z5144,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u74 Z2169 74),Z5865,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7078 u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z671,Z4392,Z671,Z671⟩,⟨(R u32 Z1575 32),Z5283,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,Z6274,Z2311,Z2311⟩,⟨Z3132,Z7330,Z3132,Z3132⟩⟩,⟨⟨Z941,Z4911,Z941,Z941⟩,⟨(R u51 Z1773 51),Z5478,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2433 112),Z6536,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3327,Z7488,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3637,(R Z7750 u119 119),(R u65 Z238 65)⟩,⟨(R u96 Z1238 96),Z5035,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u119 119),Z5743,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6802 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z534 u9 9),Z3869,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1432 32),Z5189,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,Z5978,Z2209,Z2209⟩,⟨Z2989,(R Z7103 u119 119),Z2989,Z2989⟩⟩,⟨⟨Z737,Z4632,Z737,Z737⟩,⟨(R u96 Z1607 96),Z5332,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,Z6318,Z2335,Z2335⟩,⟨Z3163,(R Z7373 u119 119),Z3163,Z3163⟩⟩,⟨⟨(R Z1012 u52 52),Z4934,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1843 u52 52),Z5537,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2472 112),Z6584,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3395,Z7530,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3454,Z7589,(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4967,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1899,Z5579,Z1899,Z1899⟩,⟨(R u113 Z2518 113),Z6636,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z310,Z3699,Z7788,Z310⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5068,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2067 112),Z5805,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2786,Z6853,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z606 74),Z4076,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u89 Z1504 89),Z5230,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2243 48),Z6108,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3031,Z7149,Z3031,Z3031⟩⟩,⟨⟨Z772,Z4773,Z772,Z772⟩,⟨(R u96 Z1652 96),Z5373,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6371,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3234,Z7414,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z155,Z3514,(R Z7608 u119 119),Z155⟩,⟨Z1148,Z4992,Z1148,Z1148⟩,⟨(R Z1950 u6 6),Z5658,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6710,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z359,Z3762,Z7817,Z359⟩,⟨Z1380,Z5110,Z1380,Z1380⟩,⟨Z2136,Z5836,Z2136,Z2136⟩,⟨(R u116 Z2878 116),Z7055,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z646,Z4216,Z646,Z646⟩,⟨(R u96 Z1547 96),Z5264,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z6156 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3078 u52 52),(R Z7303 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4875,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5427,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6422,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7459,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z194,Z3589,Z7632,Z194⟩,⟨(R u32 Z1209 32),Z5016,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z5712,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6774,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3845,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1406,Z5151,Z1406,Z1406⟩,⟨(R u74 Z2177 74),Z5871,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2959,Z7086,Z2959,Z2959⟩⟩,⟨⟨(R Z694 u10 10),Z4484,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1579 32),Z5290,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,Z6284,Z2315,Z2315⟩,⟨Z3140,Z7357,Z3140,Z3140⟩⟩,⟨⟨(R u51 Z955 51),Z4922,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u51 Z1785 51),Z5486,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2437 112),Z6544,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,Z7494,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3653,Z7761,(R u70 Z281 70)⟩,⟨(R u96 Z1245 96),Z5046,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u119 119),Z5748,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2768,Z6808,Z2768,Z2768⟩⟩,⟨⟨Z548,Z3873,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5195,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,Z5993,Z2219,Z2219⟩,⟨Z2994,Z7128,Z2994,Z2994⟩⟩,⟨⟨Z741,Z4668,Z741,Z741⟩,⟨(R u32 Z1629 32),Z5344,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2340,Z6330,Z2340,Z2340⟩,⟨Z3177,Z7381,Z3177,Z3177⟩⟩,⟨⟨Z1018,Z4938,Z1018,Z1018⟩,⟨Z1848,Z5543,Z1848,Z1848⟩,⟨(R u112 Z2476 112),(R Z6588 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3424,(R Z7535 u119 119),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3465,Z7594,(R u1 Z92 1)⟩,⟨Z1095,Z4971,Z1095,Z1095⟩,⟨Z1912,Z5585,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6650,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z322,Z3706,(R Z7792 u119 119),Z322⟩,⟨(R u89 Z1340 89),Z5072,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2079,Z5811,Z2079,Z2079⟩,⟨Z2796,(R Z6859 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,⟨Z1519,Z5236,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z6116,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,Z7156,Z3044,Z3044⟩⟩,⟨⟨Z777,Z4787,Z777,Z777⟩,⟨(R u96 Z1656 96),Z5377,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),(R Z6386 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3258 u119 119),(R Z7419 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z161,Z3522,Z7613,Z161⟩,⟨(R u21 Z1164 21),Z4996,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1956,Z5669,Z1956,Z1956⟩,⟨(R u116 Z2669 116),Z6735,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R Z379 u6 6),Z3813,(R Z7829 u119 119),(R Z379 u6 6)⟩,⟨(R u89 Z1388 89),Z5133,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2150,Z5849,Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z7063,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z654,Z4236,Z654,Z654⟩,⟨(R u96 Z1557 96),Z5268,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6234,Z2295,Z2295⟩,⟨Z3101,Z7315,Z3101,Z3101⟩⟩,⟨⟨Z922,Z4897,Z922,Z922⟩,⟨Z1752,Z5454,Z1752,Z1752⟩,⟨(R u48 Z2409 48),(R Z6434 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3319,(R Z7470 u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3616,(R Z7737 u119 119),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1216 32),Z5020,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z5724,Z1996,Z1996⟩,⟨Z2734,Z6780,Z2734,Z2734⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3859,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5164,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z5934,Z2189,Z2189⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7091 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4548,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1599 96),Z5303,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,Z6297,Z2326,Z2326⟩,⟨Z3151,Z7363,Z3151,Z3151⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4926,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5502,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z6560,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3352,Z7499,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3663,Z7768,(R u70 Z288 70)⟩,⟨(R u89 Z1287 89),Z5056,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2038 48),Z5766,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2774,(R Z6814 u119 119),Z2774,Z2774⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3877,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z5199,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,Z6002,Z2228,Z2228⟩,⟨Z2998,(R Z7133 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z747,Z4696,Z747,Z747⟩,⟨(R u32 Z1636 32),Z5353,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,(R Z6335 u119 119),Z2345,Z2345⟩,⟨Z3182,(R Z7393 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z1023,Z4942,Z1023,Z1023⟩,⟨(R u116 Z1854 116),Z5548,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2480 112),Z6597,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3433,(R Z7542 u119 119),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7551,(R u1 Z4 1)⟩,⟨Z1029,Z4947,Z1029,Z1029⟩,⟨Z1866,Z5557,Z1866,Z1866⟩,⟨(R u112 Z2485 112),(R Z6614 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z3672,Z7774,(R u70 (R Z296 u66 66) 70)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5061,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),Z5788,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2779,Z6843,Z2779,Z2779⟩⟩,⟨⟨(R Z588 u10 10),Z3885,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1476,Z5212,Z1476,Z1476⟩,⟨Z2236,(R Z6015 u119 119),Z2236,Z2236⟩,⟨Z3009,(R Z7141 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z763,Z4739,Z763,Z763⟩,⟨(R u96 Z1644 96),Z5360,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z6344,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3208,Z7402,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z7600,(R u1 Z103 1)⟩,⟨(R Z1121 u6 6),Z4977,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1923,Z5610,Z1923,Z1923⟩,⟨(R u113 Z2556 113),Z6688,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z342,Z3733,(R Z7799 u119 119),Z342⟩,⟨(R u74 Z1349 74),Z5083,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5816,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2807,Z6876,Z2807,Z2807⟩⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,⟨(R u32 Z1530 32),Z5257,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z6134,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3051 u115 115),(R Z7168 u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4818,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5397,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2388 112),Z6400,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3264,Z7445,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z186,Z3531,(R Z7623 u119 119),Z186⟩,⟨(R (R Z1196 u85 85) u119 119),Z5002,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u70 Z1966 70),Z5697,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u116 Z2674 116),Z6743,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u70 Z392 70),Z3827,Z7848,(R u70 Z392 70)⟩,⟨(R u89 Z1397 89),Z5141,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2164,Z5859,Z2164,Z2164⟩,⟨(R u113 Z2933 113),Z7069,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4284,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1572,Z5274,Z1572,Z1572⟩,⟨Z2308,Z6264,Z2308,Z2308⟩,⟨Z3121,Z7325,Z3121,Z3121⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4905,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1762 u66 66),Z5473,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2430 112),Z6444,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,(R Z7484 u119 119),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3632,(R Z7744 u119 119),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1232 96),Z5031,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z5738,Z2014,Z2014⟩,⟨(R (R Z2755 u50 50) u53 53),Z6797,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z522,Z3864,Z522,Z522⟩,⟨(R u32 Z1426 32),Z5184,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z5968,Z2204,Z2204⟩,⟨Z2984,Z7099,Z2984,Z2984⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R u96 Z1604 96),Z5309,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6312,Z2332,Z2332⟩,⟨Z3156,Z7369,Z3156,Z3156⟩⟩,⟨⟨Z991,Z4931,Z991,Z991⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u48 Z2467 48),Z6570,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3392,(R Z7527 u119 119),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3449,(R Z7563 u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1036,Z4951,Z1036,Z1036⟩,⟨(R (R Z1894 u33 33) u53 53),Z5564,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2509 113),Z6624,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z305,Z3680,Z7780,Z305⟩,⟨(R (R Z1330 u10 10) u25 25),Z5065,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2061 112),Z5801,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2783,Z6849,Z2783,Z2783⟩⟩,⟨⟨(R u74 Z595 74),Z4056,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R Z1489 u25 25),Z5224,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨Z3026,Z7145,Z3026,Z3026⟩⟩,⟨⟨Z769,Z4757,Z769,Z769⟩,⟨(R u96 Z1648 96),Z5366,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),Z6364,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3225,Z7409,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z152,Z3508,Z7604,Z152⟩,⟨(R u70 Z1140 70),Z4983,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1929,Z5649,Z1929,Z1929⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6700 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3759,(R Z7813 u119 119),(R Z349 u67 67)⟩,⟨Z1368,Z5100,Z1368,Z1368⟩,⟨(R Z2133 u73 73),Z5832,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2864,Z6881,Z2864,Z2864⟩⟩,⟨⟨(R Z640 u9 9),Z4176,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1534 32),Z5261,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R Z6153 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3073 u52 52),Z7294,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z883,Z4857,Z883,Z883⟩,⟨(R (R Z1733 u33 33) u50 50),Z5416,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z6416,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7452,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3564,(R Z7629 u119 119),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5013,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6766,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3831,Z7852,(R u74 Z498 74)⟩,⟨(R u89 Z1401 89),Z5145,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2170,Z5868,Z2170,Z2170⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7080,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z681,Z4404,Z681,Z681⟩,⟨(R u32 Z1576 32),Z5284,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,Z6276,Z2312,Z2312⟩,⟨Z3133,Z7331,Z3133,Z3133⟩⟩,⟨⟨Z942,Z4913,Z942,Z942⟩,⟨(R u51 Z1775 51),Z5479,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2434 112),Z6538,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,Z7491,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3639,Z7752,(R u70 Z275 70)⟩,⟨(R u96 Z1241 96),Z5036,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z5744,Z2025,Z2025⟩,⟨Z2762,Z6803,Z2762,Z2762⟩⟩,⟨⟨(R Z538 u9 9),Z3870,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1440 96),Z5192,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2210,Z5980,Z2210,Z2210⟩,⟨Z2990,Z7104,Z2990,Z2990⟩⟩,⟨⟨Z738,Z4640,Z738,Z738⟩,⟨(R u96 Z1608 96),Z5337,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2337,Z6320,Z2337,Z2337⟩,⟨Z3165,Z7375,Z3165,Z3165⟩⟩,⟨⟨(R Z1014 u52 52),Z4935,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1845,Z5540,Z1845,Z1845⟩,⟨(R u112 Z2473 112),(R Z6585 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3397,Z7531,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3455,Z7590,(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4968,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1900,Z5580,Z1900,Z1900⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6638 u119 119),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z317,Z3701,Z7789,Z317⟩,⟨(R u89 Z1337 89),Z5069,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2070 112),Z5807,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z2792 51),Z6854,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z616,Z4092,Z616,Z616⟩,⟨(R u89 Z1505 89),Z5231,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2247 48),Z6110,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3032,Z7150,Z3032,Z3032⟩⟩,⟨⟨Z773,Z4779,Z773,Z773⟩,⟨(R u96 Z1653 96),Z5374,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6372,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3235,Z7415,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z158,Z3517,Z7609,Z158⟩,⟨(R u21 Z1160 21),Z4993,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1951,Z5665,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6712,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z360,Z3763,(R Z7823 u119 119),Z360⟩,⟨(R Z1381 u25 25),Z5122,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2138,Z5837,Z2138,Z2138⟩,⟨(R u116 Z2879 116),Z7058,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z647,Z4220,Z647,Z647⟩,⟨(R u96 Z1548 96),Z5265,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z6160,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u116 Z3080 116),Z7307,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4878,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5429,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6424,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7460,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3613,Z7733,(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),Z5017,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1991,Z5714,Z1991,Z1991⟩,⟨(R u113 Z2713 113),(R Z6775 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3848,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1411,Z5152,Z1411,Z1411⟩,⟨(R u74 Z2180 74),Z5872,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2962,Z7087,Z2962,Z2962⟩⟩,⟨⟨(R Z695 u6 6),Z4508,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1580 32),Z5291,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2316,Z6288,Z2316,Z2316⟩,⟨Z3141,(R Z7358 u119 119),Z3141,Z3141⟩⟩,⟨⟨(R Z957 u17 17),Z4923,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1787 u33 33),Z5487,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2456 48),Z6552,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,Z7496,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3656,(R Z7764 u119 119),(R u70 Z282 70)⟩,⟨(R u96 Z1247 96),Z5049,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2029 u119 119),Z5749,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2769,Z6809,Z2769,Z2769⟩⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5196,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,Z5995,Z2224,Z2224⟩,⟨Z2995,Z7129,Z2995,Z2995⟩⟩,⟨⟨Z742,Z4676,Z742,Z742⟩,⟨(R u32 Z1632 32),Z5345,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,Z6332,Z2342,Z2342⟩,⟨Z3179,(R Z7388 u119 119),Z3179,Z3179⟩⟩,⟨⟨(R u116 Z1019 116),Z4939,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1850 116),Z5544,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2477 112),Z6592,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3425,Z7536,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3467,Z7595,(R u1 Z99 1)⟩,⟨(R u21 Z1096 21),Z4972,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1918,Z5586,Z1918,Z1918⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6676 u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z323,Z3708,(R Z7793 u119 119),Z323⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5074,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨Z2797,Z6861,Z2797,Z2797⟩⟩,⟨⟨Z622,Z4144,Z622,Z622⟩,⟨(R u32 Z1520 32),Z5237,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z6118,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3046 u115 115),(R Z7163 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4802,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5379,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),(R Z6388 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3259 u119 119),Z7420,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z164,Z3524,(R Z7614 u119 119),Z164⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨(R u70 Z1957 70),Z5671,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u116 Z2670 116),Z6738,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u70 Z380 70),Z3823,Z7832,(R u70 Z380 70)⟩,⟨(R u89 Z1389 89),Z5137,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2153,Z5852,Z2153,Z2153⟩,⟨(R u113 Z2924 113),(R Z7064 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z658,Z4240,Z658,Z658⟩,⟨(R u96 Z1558 96),Z5269,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2302,Z6236,Z2302,Z2302⟩,⟨Z3105,(R Z7316 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z924,Z4900,Z924,Z924⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨(R u48 Z2410 48),(R Z6435 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,Z7472,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3617,Z7738,(R u1 Z212 1)⟩,⟨(R u32 Z1218 32),Z5021,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,Z5727,Z1997,Z1997⟩,⟨Z2748,Z6786,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R u32 Z1419 32),Z5167,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,Z5943,Z2193,Z2193⟩,⟨(R (R Z2971 u50 50) u57 57),Z7092,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4568,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1600 96),Z5304,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,Z6298,Z2327,Z2327⟩,⟨Z3152,Z7365,Z3152,Z3152⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4927,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5504,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),Z6564,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3359,Z7500,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3665,Z7769,(R u70 Z289 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5057,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2039 48),Z5771,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2775,Z6815,Z2775,Z2775⟩⟩,⟨⟨(R Z563 u67 67),Z3878,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1457 96),Z5201,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z6004,Z2229,Z2229⟩,⟨Z2999,Z7135,Z2999,Z2999⟩⟩,⟨⟨Z748,Z4708,Z748,Z748⟩,⟨(R u32 Z1638 32),Z5355,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2346,(R Z6336 u119 119),Z2346,Z2346⟩,⟨Z3184,Z7395,Z3184,Z3184⟩⟩,⟨⟨(R u116 Z1024 116),Z4943,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1856 116),Z5549,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2481 112),Z6600,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3434,Z7544,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R Z7557 u119 119),(R u1 Z8 1)⟩,⟨(R u116 Z1030 116),Z4948,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z6616 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z3675,Z7775,(R u70 (R Z298 u66 66) 70)⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5792,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2780,(R Z6844 u119 119),Z2780,Z2780⟩⟩,⟨⟨Z590,Z3886,Z590,Z590⟩,⟨(R u21 Z1480 21),Z5217,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2237,(R Z6016 u119 119),Z2237,Z2237⟩,⟨(R u51 Z3016 51),Z7142,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z764,Z4743,Z764,Z764⟩,⟨(R u96 Z1645 96),Z5362,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z6346,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3210,Z7403,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R Z7601 u119 119),(R u1 Z104 1)⟩,⟨(R u70 Z1133 70),Z4978,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨(R u113 Z2557 113),(R Z6692 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3741,Z7801,Z346⟩,⟨(R u74 Z1350 74),Z5091,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5819,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2811 u53 53),(R Z6878 u119 119),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z633,Z4164,Z633,Z633⟩,⟨(R u32 Z1531 32),Z5258,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z6136,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3052,(R Z7169 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4848,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5403,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),Z6410,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7446,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3533,Z7624,Z187⟩,⟨(R (R Z1197 u85 85) u119 119),Z5004,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u70 Z1969 70),Z5701,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z6744 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z398,Z3828,(R Z7849 u119 119),Z398⟩,⟨(R u89 Z1398 89),Z5142,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u74 Z2166 74),Z5862,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7073,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4384,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1573 32),Z5275,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2309,Z6266,Z2309,Z2309⟩,⟨(R (R Z3130 u53 53) u57 57),Z7327,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4907,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1763 u66 66),Z5476,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2431 112),Z6448,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3325,(R Z7485 u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3633,Z7746,(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),Z5033,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z5741,Z2016,Z2016⟩,⟨(R (R Z2756 u50 50) u53 53),Z6798,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z531,Z3866,Z531,Z531⟩,⟨(R u32 Z1430 32),Z5185,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z5970,Z2205,Z2205⟩,⟨Z2985,Z7100,Z2985,Z2985⟩⟩,⟨⟨Z735,Z4620,Z735,Z735⟩,⟨(R u96 Z1605 96),Z5312,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,Z6314,Z2333,Z2333⟩,⟨Z3157,Z7370,Z3157,Z3157⟩⟩,⟨⟨Z992,Z4932,Z992,Z992⟩,⟨Z1833,Z5524,Z1833,Z1833⟩,⟨(R u48 Z2468 48),Z6572,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3393,Z7528,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3451,Z7566,(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),Z4952,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5565,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2515 113),Z6626,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3688,Z7781,Z308⟩,⟨(R Z1333 u10 10),Z5066,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2064 112),Z5803,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2784,Z6851,Z2784,Z2784⟩⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,⟨(R u89 Z1498 89),Z5225,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨Z3028,Z7147,Z3028,Z3028⟩⟩,⟨⟨Z770,Z4760,Z770,Z770⟩,⟨(R u96 Z1650 96),Z5367,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6368,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3226,Z7410,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z153,Z3509,Z7605,Z153⟩,⟨(R u70 Z1141 70),Z4985,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1930,Z5652,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6703,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3760,(R Z7814 u119 119),(R Z351 u67 67)⟩,⟨Z1377,Z5104,Z1377,Z1377⟩,⟨(R Z2134 u73 73),Z5833,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2865 u52 52),Z6883,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z643 u9 9),Z4184,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1535 32),Z5262,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z6154 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3075,Z7298,Z3075,Z3075⟩⟩,⟨⟨Z894,Z4858,Z894,Z894⟩,⟨(R Z1734 u33 33),Z5417,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2403 48),Z6418,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7454,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3566,Z7630,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z5014,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1981,Z5710,Z1981,Z1981⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6769,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3832,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 Z1402 89),Z5146,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u74 Z2171 74),Z5869,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4476,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1577 32),Z5287,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,(R Z6280 u119 119),Z2313,Z2313⟩,⟨Z3135,Z7353,Z3135,Z3135⟩⟩,⟨⟨(R u51 Z943 51),Z4916,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u51 Z1782 51),Z5480,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2435 112),Z6540,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,Z7492,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3641,Z7753,(R u70 Z276 70)⟩,⟨(R u96 Z1242 96),Z5042,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2026 u119 119),Z5745,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2763,Z6804,Z2763,Z2763⟩⟩,⟨⟨Z544,Z3871,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5193,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2211,Z5990,Z2211,Z2211⟩,⟨Z2991,Z7105,Z2991,Z2991⟩⟩,⟨⟨Z739,Z4648,Z739,Z739⟩,⟨(R u32 Z1627 32),Z5340,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2338,Z6322,Z2338,Z2338⟩,⟨Z3175,Z7378,Z3175,Z3175⟩⟩,⟨⟨Z1016,Z4936,Z1016,Z1016⟩,⟨Z1846,Z5541,Z1846,Z1846⟩,⟨(R u112 Z2474 112),(R Z6586 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3399,Z7532,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3456,Z7592,(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4969,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1901,Z5582,Z1901,Z1901⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6640 u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z319,Z3703,Z7790,Z319⟩,⟨(R u89 Z1338 89),Z5070,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2071 112),Z5809,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z2794 51),Z6855,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨(R u89 Z1511 89),Z5233,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2248 48),Z6112,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3035,Z7153,Z3035,Z3035⟩⟩,⟨⟨Z774,Z4782,Z774,Z774⟩,⟨(R u96 Z1654 96),Z5375,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6376,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3236,Z7416,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z159,Z3519,Z7610,Z159⟩,⟨(R u21 Z1161 21),Z4994,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u70 Z1954 70),Z5666,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u116 Z2667 116),Z6732,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R Z377 u6 6),Z3764,Z7825,(R Z377 u6 6)⟩,⟨(R Z1383 u25 25),Z5127,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2141,Z5845,Z2141,Z2141⟩,⟨(R u116 Z2885 116),Z7059,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z648,Z4228,Z648,Z648⟩,⟨(R u96 Z1549 96),Z5266,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z6162,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u116 Z3086 116),Z7310,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4879,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1749,Z5430,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z6432,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3317,(R Z7464 u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3614,Z7734,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1212 32),Z5018,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1992,Z5715,Z1992,Z1992⟩,⟨(R u113 Z2724 113),Z6777,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3849,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1413,Z5154,Z1413,Z1413⟩,⟨(R u74 Z2182 74),Z5882,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7088,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4512,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1581 32),Z5293,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,Z6294,Z2318,Z2318⟩,⟨Z3146,Z7360,Z3146,Z3146⟩⟩,⟨⟨Z967,Z4924,Z967,Z967⟩,⟨Z1796,Z5499,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R Z6554 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,(R Z7497 u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3658,(R Z7765 u119 119),(R u70 Z283 70)⟩,⟨(R u89 Z1281 89),Z5053,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2032 48),Z5752,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2771,Z6810,Z2771,Z2771⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3875,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,Z5996,Z2226,Z2226⟩,⟨Z2996,Z7130,Z2996,Z2996⟩⟩,⟨⟨Z743,Z4688,Z743,Z743⟩,⟨(R u32 Z1633 32),Z5346,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,(R Z6333 u119 119),Z2343,Z2343⟩,⟨Z3180,Z7390,Z3180,Z3180⟩⟩,⟨⟨Z1021,Z4940,Z1021,Z1021⟩,⟨Z1851,Z5545,Z1851,Z1851⟩,⟨(R u112 Z2478 112),Z6594,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,Z7537,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3488,Z7596,(R u1 Z100 1)⟩,⟨(R u21 Z1100 21),Z4973,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1919,Z5588,Z1919,Z1919⟩,⟨(R u113 Z2553 113),Z6680,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z326,Z3710,Z7794,Z326⟩,⟨(R u89 Z1342 89),Z5077,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2084,Z5813,Z2084,Z2084⟩,⟨(R u51 Z2804 51),Z6864,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z626,Z4148,Z626,Z626⟩,⟨(R u32 Z1521 32),Z5242,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z6120,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3047 u115 115),Z7164,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4808,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5380,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z6390,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3260,Z7421,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z165,Z3525,Z7615,Z165⟩,⟨Z1173,Z4999,Z1173,Z1173⟩,⟨(R u70 Z1959 70),Z5679,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u116 Z2671 116),Z6739,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u70 Z382 70),Z3824,(R Z7843 u119 119),(R u70 Z382 70)⟩,⟨(R u89 Z1390 89),Z5138,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2158 u10 10),Z5855,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2927 113),Z7065,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z660,Z4248,Z660,Z660⟩,⟨(R u96 Z1559 96),Z5270,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2303,Z6254,Z2303,Z2303⟩,⟨Z3108,Z7322,Z3108,Z3108⟩⟩,⟨⟨Z927,Z4902,Z927,Z927⟩,⟨Z1759,Z5466,Z1759,Z1759⟩,⟨(R u48 Z2411 48),(R Z6436 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3321,(R Z7479 u119 119),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3618,Z7739,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1219 32),Z5028,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1998,Z5730,Z1998,Z1998⟩,⟨Z2749,(R Z6789 u119 119),Z2749,Z2749⟩⟩,⟨⟨Z517,Z3861,Z517,Z517⟩,⟨(R u32 Z1420 32),Z5173,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2198,Z5951,Z2198,Z2198⟩,⟨Z2978,Z7093,Z2978,Z2978⟩⟩,⟨⟨(R u70 Z705 70),Z4584,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1601 96),Z5305,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2328,Z6299,Z2328,Z2328⟩,⟨Z3153,(R Z7366 u119 119),Z3153,Z3153⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4928,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5505,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2463 48),Z6566,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3384,Z7522,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3666,Z7771,(R u70 Z293 70)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5058,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2041 48),Z5776,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2776,Z6817,Z2776,Z2776⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3879,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5203,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨(R u51 Z3004 51),Z7137,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z749,Z4716,Z749,Z749⟩,⟨(R u32 Z1640 32),Z5356,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨Z3189,Z7397,Z3189,Z3189⟩⟩,⟨⟨(R u116 Z1025 116),Z4944,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1860 116),Z5551,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2482 112),Z6602,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3436,Z7545,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3446,(R Z7561 u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1031 116),Z4949,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1873,Z5561,Z1873,Z1873⟩,⟨(R u113 Z2507 113),Z6620,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z3677,Z7777,(R u70 (R Z299 u66 66) 70)⟩,⟨Z1325,Z5063,Z1325,Z1325⟩,⟨(R u48 Z2050 48),Z5794,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2781,Z6846,Z2781,Z2781⟩⟩,⟨⟨(R Z591 u10 10),Z3976,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u21 Z1481 21),Z5221,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨Z3018,Z7143,Z3018,Z3018⟩⟩,⟨⟨Z766,Z4751,Z766,Z766⟩,⟨(R u96 Z1646 96),Z5363,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z6348,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,Z7404,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7602,Z141⟩,⟨(R u70 Z1137 70),Z4979,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1925,Z5612,Z1925,Z1925⟩,⟨(R u113 Z2558 113),(R Z6696 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3756,(R Z7808 u119 119),(R Z347 u67 67)⟩,⟨(R u74 Z1353 74),Z5092,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2110,Z5830,Z2110,Z2110⟩,⟨Z2840,(R Z6879 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z634,Z4168,Z634,Z634⟩,⟨(R u32 Z1532 32),Z5259,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z6138,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3056,Z7170,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4851,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5405,Z1712,Z1712⟩,⟨(R u112 Z2390 112),Z6413,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7449 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3536,(R Z7627 u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5006,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u70 Z1970 70),Z5704,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6746,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z404,Z3829,(R Z7850 u119 119),Z404⟩,⟨(R u89 Z1399 89),Z5143,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2167,Z5864,Z2167,Z2167⟩,⟨(R u113 Z2936 113),Z7077,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4388,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1574 32),Z5280,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7328 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z936,Z4910,Z936,Z936⟩,⟨Z1765,Z5477,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6534,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3326,Z7486,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3635,Z7747,(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5034,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5742,Z2021,Z2021⟩,⟨(R (R Z2757 u50 50) u53 53),Z6799,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z533 u9 9),Z3868,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1431 32),Z5186,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,Z5976,Z2208,Z2208⟩,⟨Z2988,Z7102,Z2988,Z2988⟩⟩,⟨⟨Z736,Z4628,Z736,Z736⟩,⟨(R u96 Z1606 96),Z5327,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,Z6316,Z2334,Z2334⟩,⟨Z3158,Z7372,Z3158,Z3158⟩⟩,⟨⟨Z1010,Z4933,Z1010,Z1010⟩,⟨(R Z1839 u52 52),Z5534,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u48 Z2471 48),Z6574,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3394,Z7529,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3452,Z7588,(R u1 Z39 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4966,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5578,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),Z6628,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z309,Z3697,(R Z7787 u119 119),Z309⟩,⟨(R u89 Z1335 89),Z5067,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2065 112),Z5804,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2785,(R Z6852 u119 119),Z2785,Z2785⟩⟩,⟨⟨(R u74 Z605 74),Z4068,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u89 Z1499 89),Z5227,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2242,Z6026,Z2242,Z2242⟩,⟨Z3029,(R Z7148 u119 119),Z3029,Z3029⟩⟩,⟨⟨Z771,Z4763,Z771,Z771⟩,⟨(R u96 Z1651 96),Z5368,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6370,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3228,Z7413,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z154,Z3510,Z7607,Z154⟩,⟨(R Z1143 u85 85),Z4991,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1948 u6 6),Z5653,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6704,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z353,Z3761,Z7815,Z353⟩,⟨Z1379,Z5105,Z1379,Z1379⟩,⟨(R Z2135 u73 73),Z5834,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z2866 u52 52),Z7054,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z644 u9 9),Z4212,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1546 96),Z5263,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z6155 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3077 u52 52),Z7300,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4863,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5423,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6420,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7457 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3572,Z7631,(R Z192 u67 67)⟩,⟨(R u32 Z1206 32),Z5015,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1989,Z5711,Z1989,Z1989⟩,⟨(R u116 Z2680 116),Z6770,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3842,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1405,Z5147,Z1405,Z1405⟩,⟨(R u74 Z2172 74),Z5870,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2958,Z7085,Z2958,Z2958⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4480,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1578 32),Z5288,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,Z6282,Z2314,Z2314⟩,⟨Z3138,Z7354,Z3138,Z3138⟩⟩,⟨⟨(R u51 Z946 51),Z4921,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u51 Z1784 51),Z5484,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2436 112),Z6542,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,Z7493,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3651,(R Z7759 u119 119),(R u70 Z277 70)⟩,⟨(R u96 Z1244 96),Z5044,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u119 119),Z5746,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2764,Z6805,Z2764,Z2764⟩⟩,⟨⟨Z545,Z3872,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5194,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z5992,Z2217,Z2217⟩,⟨Z2993,Z7106,Z2993,Z2993⟩⟩,⟨⟨Z740,Z4652,Z740,Z740⟩,⟨(R u32 Z1628 32),Z5342,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2339,Z6324,Z2339,Z2339⟩,⟨Z3176,(R Z7379 u119 119),Z3176,Z3176⟩⟩,⟨⟨Z1017,Z4937,Z1017,Z1017⟩,⟨(R u116 Z1847 116),Z5542,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2475 112),(R Z6587 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3422,Z7534,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3460,(R Z7593 u119 119),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4970,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1911,Z5583,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6648,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z320,Z3704,(R Z7791 u119 119),Z320⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5071,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u112 Z2073 112),Z5810,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2795,Z6856,Z2795,Z2795⟩⟩,⟨⟨Z620,Z4124,Z620,Z620⟩,⟨(R Z1516 u85 85),Z5234,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2249 48),Z6114,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3037,(R Z7154 u119 119),Z3037,Z3037⟩⟩,⟨⟨Z775,Z4783,Z775,Z775⟩,⟨(R u96 Z1655 96),Z5376,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6384,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3253,Z7418,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z160,Z3521,Z7611,Z160⟩,⟨(R u21 Z1162 21),Z4995,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1955,Z5667,Z1955,Z1955⟩,⟨(R u116 Z2668 116),Z6734,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z378,Z3810,(R Z7828 u119 119),Z378⟩,⟨Z1385,Z5128,Z1385,Z1385⟩,⟨Z2144,Z5846,Z2144,Z2144⟩,⟨(R Z2890 u119 119),Z7060,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z653,Z4232,Z653,Z653⟩,⟨(R u96 Z1556 96),Z5267,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6168,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u116 Z3092 116),Z7312,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z920,Z4896,Z920,Z920⟩,⟨Z1750,Z5453,Z1750,Z1750⟩,⟨(R u48 Z2408 48),(R Z6433 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3318,Z7466,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3615,Z7736,(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z5019,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z5720,Z1993,Z1993⟩,⟨(R (R Z2731 u85 85) u119 119),Z6779,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3854,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5160,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,Z5895,Z2183,Z2183⟩,⟨(R (R Z2968 u50 50) u57 57),Z7090,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4536,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u32 Z1582 32),Z5298,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,Z6296,Z2319,Z2319⟩,⟨Z3147,Z7362,Z3147,Z3147⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4925,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1812 u115 115),Z5501,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2458 48),(R Z6556 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3341,Z7498,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3661,Z7766,(R u70 Z287 70)⟩,⟨(R u89 Z1284 89),Z5055,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2035 48),Z5760,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3876,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5198,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,Z5998,Z2227,Z2227⟩,⟨Z2997,Z7132,Z2997,Z2997⟩⟩,⟨⟨Z744,Z4692,Z744,Z744⟩,⟨(R u32 Z1635 32),Z5347,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2344,(R Z6334 u119 119),Z2344,Z2344⟩,⟨Z3181,(R Z7392 u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u116 Z1022 116),Z4941,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1852 116),Z5546,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2479 112),Z6596,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3432,Z7539,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3491,Z7597,(R u1 Z101 1)⟩,⟨(R u21 Z1102 21),Z4974,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1920,Z5597,Z1920,Z1920⟩,⟨(R u113 Z2554 113),Z6684,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z335,Z3715,Z7796,Z335⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5078,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5814,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u51 Z2805 51),(R Z6865 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z627,Z4152,Z627,Z627⟩,⟨(R u32 Z1522 32),Z5247,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6130,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3049 u115 115),Z7165,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4811,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5389,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),Z6396,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3261 u119 119),Z7422,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z3528,Z7616,Z184⟩,⟨Z1180,Z5000,Z1180,Z1180⟩,⟨(R u70 Z1960 70),Z5686,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u116 Z2672 116),Z6740,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z385,Z3825,(R Z7844 u119 119),Z385⟩,⟨Z1394,Z5139,Z1394,Z1394⟩,⟨(R Z2159 u10 10),Z5856,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7066,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z665 u73 73),Z4276,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1560 96),Z5271,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2305,Z6256,Z2305,Z2305⟩,⟨Z3109,Z7323,Z3109,Z3109⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4903,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1760 u66 66),Z5467,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2428 112),Z6440,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,Z7481,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3619,Z7741,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1221 32),Z5029,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,Z5731,Z2004,Z2004⟩,⟨Z2750,Z6791,Z2750,Z2750⟩⟩,⟨⟨Z518,Z3862,Z518,Z518⟩,⟨(R u32 Z1424 32),Z5178,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,Z5958,Z2202,Z2202⟩,⟨Z2979,Z7097,Z2979,Z2979⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4588,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u96 Z1602 96),Z5306,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z6300,Z2329,Z2329⟩,⟨Z3154,Z7367,Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4929,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z6568,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3385,Z7523,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3668,(R Z7772 u119 119),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5059,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2044 48),Z5785,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2777,Z6839,Z2777,Z2777⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1466,Z5205,Z1466,Z1466⟩,⟨Z2231,(R Z6013 u119 119),Z2231,Z2231⟩,⟨Z3005,Z7138,Z3005,Z3005⟩⟩,⟨⟨Z761,Z4720,Z761,Z761⟩,⟨(R u32 Z1642 32),Z5357,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,Z6340,Z2348,Z2348⟩,⟨Z3206,Z7398,Z3206,Z3206⟩⟩,⟨⟨Z1027,Z4945,Z1027,Z1027⟩,⟨(R u116 Z1863 116),Z5554,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2483 112),Z6604,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,(R Z7548 u119 119),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33234 ok33234)
