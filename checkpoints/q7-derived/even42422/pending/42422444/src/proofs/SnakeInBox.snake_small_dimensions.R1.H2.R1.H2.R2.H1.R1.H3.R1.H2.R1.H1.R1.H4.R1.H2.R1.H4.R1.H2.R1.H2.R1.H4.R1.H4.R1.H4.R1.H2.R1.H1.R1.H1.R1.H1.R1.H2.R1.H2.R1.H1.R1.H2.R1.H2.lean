import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s32413 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3473761) (lf 17314627618) (lf 17314627618)) (node (lf 133603213615283) (lf 9372080975723843518480) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432081) (lf 1318924) (lf 14027432081) (lf 14027432081)) (node (lf 16846315699) (lf 7748380190965030502422) (lf 16846315699) (lf 16846315699))) (node (node (lf 47832447049751) (lf 711647910458277904) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 7822257242551085383708) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 141300532297754) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 137450094542886) (lf 2072701) (lf 2072701))) (node (node (lf 122056529404054) (lf 1144001175226966046) (lf 122056529404054) (lf 122056529404054)) (node (lf 17114325151) (lf 6641611587432091074604) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 16778215457) (lf 6376087631) (lf 6376087631)) (lf 3375377)) (node (node (lf 12416524425) (lf 981902372551442467) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614661) (lf 8043744288718243676218) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549839560) (lf 891802890870751246) (lf 136355549839560) (lf 136355549839560)) (lf 3277107))) (node (node (node (lf 109962438246537) (lf 3309935) (lf 109962438246537) (lf 109962438246537)) (node (lf 103915996995749) (lf 7822194189957278826520) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538430163) (lf 141299189956622) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684415537923153974) (lf 1107975676205760538) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 48929945346057) (lf 1134986279256612880) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178124558541550665754) (lf 9371927859933582409756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 1157540563961659428) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 137452107808836) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1351717) (lf 963865983540641827) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 8855274919476792344620) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 9127018504) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 15906218149) (lf 1144052852273938467) (lf 15906218149) (lf 15906218149)) (node (lf 51132458639373) (lf 9298239990318203011150) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722466349) (lf 16509747214) (lf 62129722466349) (lf 62129722466349)) (lf 3408193))) (node (node (node (lf 1216014782356914191) (lf 3309943) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 65424633159703) (lf 6862900449926877265948) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 10804740116) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 91270471270436) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50031738724379) (lf 1116976278525206552) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 8043591150937750011934) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185242) (lf 1107983375673507890) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1056893) (lf 137454926381166) (lf 1056893) (lf 1056893))) (node (node (lf 1324087979945549858) (lf 837769590745808950) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459208065542299714) (lf 9372080992216517935150) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1826977) (lf 114700) (lf 1826977) (lf 1826977)) (lf 3473695)) (node (node (lf 16040583343) (lf 8043483056850111528976) (lf 16040583343) (lf 16040583343)) (node (lf 44535523106831) (lf 10805583884) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1125990074983677972) (lf 1957999) (lf 1957999)) (lf 3342663))) (node (node (node (lf 114359947894920) (lf 3441021) (lf 114359947894920) (lf 114359947894920)) (node (lf 7010591510958326464662) (lf 8043555121041219354652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 747686058896179222) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243630651) (lf 135250937036836) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14765260957) (lf 1144000075715076124) (lf 14765260957) (lf 14765260957)) (node (lf 4228341791) (lf 8043699237328807100446) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1157540566243360838) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 10920724719606218145800) (lf 1117004865827602467) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117661570236615) (lf 8043708257722201391158) (lf 117661570236615) (lf 117661570236615)) (node (lf 1941733) (lf 11945787404) (lf 1941733) (lf 1941733)) (lf 3424553)) (node (node (lf 11879702673) (lf 7600833256674315042832) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 1157554855733985288) (lf 5436465229) (lf 5436465229)) (node (lf 131957436039342) (lf 15838576660) (lf 131957436039342) (lf 131957436039342)) (lf 3227987)))) (node (node (node (node (lf 40134926016521) (lf 3162467) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053122248883) (lf 8043483061248158040088) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728595) (lf 135250735710220) (lf 1728595) (lf 1728595)) (node (lf 8389599285) (lf 7748515298953851863062) (lf 8389599285) (lf 8389599285))) (node (node (lf 100615985504407) (lf 783705504496336912) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 2105370) (lf 5973385289) (lf 5973385289)) (node (lf 8389501021) (lf 108863597101106) (lf 8389501021) (lf 8389501021))) (node (node (lf 1318945) (lf 1144006672784883747) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 7379508371979579588652) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1157554860700041298) (lf 8523604055) (lf 8523604055)) (lf 3490065)) (node (node (lf 1532077) (lf 1144031961552699459) (lf 1532077) (lf 1532077)) (node (lf 14027399367) (lf 9371927876426256826426) (lf 14027399367) (lf 14027399367)) (node (lf 136355549610152) (lf 1107975676205760526) (lf 136355549610152) (lf 136355549610152)) (lf 3359031))) (node (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 101167217918116) (lf 7822230218754297856024) (lf 101167217918116) (lf 101167217918116)) (node (lf 46734814781461) (lf 270350) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775538391) (lf 1125991174495322138) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84626873552489231146975240) (lf 702645109250031640) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845873339) (lf 8043537107742221467678) (lf 16845873339) (lf 16845873339)) (node (lf 9150562459341049888920) (lf 891803996489564198) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634616894) (lf 135253218738246) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315079681447600162) (lf 1144009971319816227) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1515697) (lf 9150485875051465343020) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 91268592222216) (lf 778329) (lf 778329)) (lf 3195163)) (node (node (lf 1062952877965025444) (lf 6198790635077291409424) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12249052440094493409292) (lf 9298239993616737894484) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507057823917) (lf 1126015363751493646) (lf 132507057823917) (lf 132507057823917)) (lf 3522881))) (node (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730988573316399126) (lf 7822131141761518780444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641470535) (lf 97867339808788) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147449) (lf 9224119724561060380708) (lf 8121147449) (lf 8121147449))) (node (node (lf 1270064576834273307) (lf 711654507528044572) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107381) (lf 7379535385880762466334) (lf 12685107381) (lf 12685107381)) (node (lf 122060556427474) (lf 13153894433) (lf 122060556427474) (lf 122060556427474)) (lf 2105597)) (node (node (lf 11678318759) (lf 1116992771199623222) (lf 11678318759) (lf 11678318759)) (node (lf 1026937276964864197) (lf 7822257255745224917044) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810593) (lf 97859890479116) (lf 1810593) (lf 1810593)) (lf 3195173)) (node (node (lf 3288719405) (lf 6641539514444890226704) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407095878) (lf 141296371073032) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129856700463) (lf 1062940778772611092) (lf 62129856700463) (lf 62129856700463)) (lf 3539273))) (node (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 7527055294175667142684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 17248206870) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946306040904549089338) (lf 97867675353126) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1302559) (lf 837756396002107422) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9371873817837565493278) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 1157560357452955718) (lf 14832853205) (lf 14832853205)) (lf 3449251)) (node (node (lf 92919941079177) (lf 954876376337989667) (lf 92919941079177) (lf 92919941079177)) (node (lf 14362984647) (lf 9298140897932261146678) (lf 14362984647) (lf 14362984647)) (node (lf 15906676901) (lf 14093533196) (lf 15906676901) (lf 15906676901)) (lf 3375405)) (node (node (lf 16174686381) (lf 9150359758868735950864) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 10804641804) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132323242064) (lf 1062964968028782612) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359063)))) (node (node (node (node (lf 1188989886728896521) (lf 3309923) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 29140480991253) (lf 6862900447727854010392) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157712302146) (lf 17247141902) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 204517216518196) (lf 129752439291926) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 100066162573463) (lf 918813493921603600) (lf 100066162573463) (lf 100066162573463)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 801730904430362660) (lf 5973286937) (lf 5973286937)) (node (lf 139105067049149) (lf 135251876560946) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270353) (lf 981879282806915107) (lf 270353) (lf 270353)) (node (lf 1056825) (lf 7896017206044386557996) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 1157560360003092588) (lf 8523603999) (lf 8523603999)) (lf 3277077)) (node (node (lf 26941055082509) (lf 1144034160575987747) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 9372026965513663807564) (lf 14027399365) (lf 14027399365)) (node (lf 1630370142700273771) (lf 1071947978161569806) (lf 1630370142700273771) (lf 1630370142700273771)) (lf 3522871))) (node (node (node (lf 1207006483456327693) (lf 3178869) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 31339772796967) (lf 7896134288639582126104) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 115459526115342) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 14093533210) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280507017) (lf 837753098071392280) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856947) (lf 6862972508620426952734) (lf 16845856947) (lf 16845856947)) (node (lf 67626206978075) (lf 945847192018108454) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578824383) (lf 129756465823826) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026919682631073957) (lf 927840484519862324) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 9372080991117006307372) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 115457848393736) (lf 761937) (lf 761937)) (lf 3391773)) (node (node (lf 11142112670088899641358) (lf 9371630615761105649680) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306960629957) (lf 9372026971011221946454) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 945838390622994452) (lf 139104127590605) (lf 139104127590605)) (lf 3260741))) (node (node (node (lf 26939175837705) (lf 3539321) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 9150296715071022415900) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1318932) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 107763145932836) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51129237069845) (lf 837755297094647836) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058205) (lf 7896044219945569435678) (lf 12685058205) (lf 12685058205)) (node (lf 137453853434066) (lf 945863684692525124) (lf 137453853434066) (lf 137453853434066)) (lf 3187075)) (node (node (lf 31338833174565) (lf 981886979388424227) (lf 31338833174565) (lf 31338833174565)) (node (lf 125358554316997) (lf 8043708256622689763380) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105553) (lf 10066509836) (lf 2105553) (lf 2105553)) (lf 3326245)) (node (node (lf 3288703017) (lf 8043492064049366286352) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491847) (lf 725162012505718792) (lf 131406606491847) (lf 131406606491847)) (node (lf 13503584177088541343790) (lf 945853783786012692) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3457357))) (node (node (node (lf 1243022086335823893) (lf 3473791) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655833) (lf 7822230220953321111580) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 1125988427595989014) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067229371) (lf 9224254833649393369126) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 34636696870927) (lf 963857187447529502) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 9298140884738121613342) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 17248911468) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 101716168335497) (lf 1080977167783411779) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 9372062982216054931510) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175112361) (lf 16778215436) (lf 16175112361) (lf 16175112361)) (lf 3522861)) (node (node (lf 1466419) (lf 9371765723749927010320) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 10804740108) (lf 5436416017) (lf 5436416017)) (node (lf 16175194349) (lf 6125057705276382412822) (lf 16175194349) (lf 16175194349)) (lf 3359067)))) (node (node (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074917) (lf 6641584554839210524696) (lf 4094074917) (lf 4094074917)) (node (lf 133605361361107) (lf 91270269943822) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511223) (lf 747687700647411738) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419859607) (lf 954842291477438480) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624193450011) (lf 8043744272225569259548) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 1157533966891794468) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606779068) (lf 115461874925636) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 1144008871808172067) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9371756731943835041836) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 9126903816) (lf 14967070879) (lf 14967070879)) (lf 3211543)) (node (node (lf 11068532865974057410572) (lf 1144046255204073539) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13490495625) (lf 9150548944137946316878) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 13288128526) (lf 68726792478765) (lf 68726792478765)) (lf 3506491))) (node (node (node (lf 43432789811215) (lf 3162487) (lf 43432789811215) (lf 43432789811215)) (node (lf 30239992635415) (lf 6346391615862070296604) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960776315090) (lf 141303753916430) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310192311) (lf 16778215450) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7969822190145161576584) (lf 954846689523949592) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 6862999530218191224862) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 1157533967831318578) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099197104318) (lf 130857722298476) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 1116991671687995444) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9371783754641110941742) (lf 581699) (lf 581699)) (node (lf 1827037) (lf 137448081276936) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 16040468655) (lf 6641530507245635469328) (lf 16040468655) (lf 16040468655)) (node (lf 129757137731789) (lf 9372063014101892137072) (lf 129757137731789) (lf 129757137731789)) (node (lf 1135039063399366828) (lf 882795691481792532) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211591))) (node (node (node (lf 82209907429036952849072140) (lf 3277179) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968418983) (lf 6862945485923151052828) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215052822) (lf 137449758998548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 9076689887159191650340) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280084) (lf 954848888546943004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 9297996769550045495326) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 13288874054) (lf 8389369947) (lf 8389369947)) (lf 3252619)) (node (node (lf 26940786647049) (lf 1135017065582231619) (lf 26940786647049) (lf 26940786647049)) (node (lf 1468216364308684866) (lf 9297996782744185028662) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 876579) (lf 11006148620) (lf 876579) (lf 876579)) (lf 3260711)) (node (node (lf 7583703081) (lf 6420241635954756255760) (lf 7583703081) (lf 7583703081)) (node (lf 130856783577295) (lf 891801246032773128) (lf 130856783577295) (lf 130856783577295)) (node (lf 132507191861423) (lf 1107993268392067092) (lf 132507191861423) (lf 132507191861423)) (lf 3457359))) (node (node (node (lf 1237015) (lf 684626312694005776) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 9371765730346996776988) (lf 3825541145) (lf 3825541145)) (node (lf 9076770979996205891734) (lf 91270269943834) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663513274) (lf 115459861659686) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 86441664369572614550798350) (lf 1116979577059827742) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 7822230227550390878248) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 17248927854) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 11879653541) (lf 963886874261880867) (lf 11879653541) (lf 11879653541)) (node (lf 12101460473106039095364) (lf 8043708259921224646714) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16712081609) (lf 738672804676943886) (lf 16712081609) (lf 16712081609)) (lf 3457327)) (node (node (lf 1378133375302656034) (lf 9298077826646756917264) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948559) (lf 97867339808780) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 8781388851895389683734) (lf 16846348531) (lf 16846348531)) (lf 3318163))))) (node (node (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 5829873772398985314328) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948553) (lf 115459526115340) (lf 16174948553) (lf 16174948553)) (node (lf 16309182643) (lf 9076545764274534137878) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252047977422454807) (lf 756683906732064784) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 7896044218846057807900) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 270362) (lf 5973401673) (lf 5973401673)) (node (lf 8389615725) (lf 9076743931454231822374) (lf 8389615725) (lf 8389615725))) (node (node (lf 999903581619609750) (lf 810740296400142376) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9371806279240076607646) (lf 7527055302971760164908) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 16778535034) (lf 8523604059) (lf 8523604059)) (lf 3408145)) (node (node (lf 6789194545579406164104) (lf 1117010363385823299) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 8855419042361449857082) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355549839528) (lf 11006148622) (lf 136355549839528) (lf 136355549839528)) (lf 3309875))) (node (node (node (lf 109962438312073) (lf 3375473) (lf 109962438312073) (lf 109962438312073)) (node (lf 846777897163571364) (lf 7600842268271616311320) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 133055538446547) (lf 107762944606222) (lf 133055538446547) (lf 133055538446547)) (node (lf 1684412239320891446) (lf 1125990074983677978) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759285257) (lf 1143993478645309456) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751533025091610) (lf 9372026939125384740892) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885001) (lf 1157560355171254308) (lf 16711885001) (lf 16711885001)) (node (lf 69827243728991) (lf 115462009143366) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 29140078370853) (lf 981880382318559267) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 7896107278036934131756) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 90169080578056) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 15906349229) (lf 1144052852273938499) (lf 15906349229) (lf 15906349229)) (node (lf 59928551661581) (lf 9372026966613175435342) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 16778215438) (lf 68726792233005) (lf 68726792233005)) (lf 3440961))) (node (node (node (lf 1216014783430656015) (lf 3342711) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 93694038668630720082395158) (lf 7379409283991684235292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254355) (lf 8657256468) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050111280234678) (lf 8707610890496253411364) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 50031738740763) (lf 1134990677303123992) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 6863008537417445982238) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 1157560356110778418) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 137455463252086) (lf 1056889) (lf 1056889))) (node (node (lf 1324087980348203042) (lf 954863182198366262) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1459212463588810818) (lf 7822239241346715402292) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810649) (lf 1744994316) (lf 1810649) (lf 1810649)) (lf 3490079)) (node (node (lf 131404458746023) (lf 9371648630159615164432) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 10805583886) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574827) (lf 882796790993436692) (lf 69826572574827) (lf 69826572574827)) (lf 3424585))) (node (node (node (lf 114361021759633) (lf 3473789) (lf 114361021759633) (lf 114361021759633)) (node (lf 9076653869361651925158) (lf 9297933718055750565916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 1157522970835828758) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 137449960325156) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120958896832669) (lf 783713199668355102) (lf 120958896832669) (lf 120958896832669)) (node (lf 8523341883) (lf 7896134291938117009438) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1062958374515998790) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 10920724719606218129416) (lf 1135019264605519907) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117661570236615) (lf 9150512902146787754038) (lf 117661570236615) (lf 117661570236615)) (node (lf 1876165) (lf 945853783786012684) (lf 1876165) (lf 1876165)) (lf 3457321)) (node (node (lf 16174686383) (lf 7895981161854204739600) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 1071945231127920648) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788145326) (lf 15972810772) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3277139)))) (node (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 133053390684339) (lf 6198817661073102192664) (lf 133053390684339) (lf 133053390684339)) (node (lf 50033618231379) (lf 137449758998540) (lf 50033618231379) (lf 50033618231379)) (node (lf 8120868917) (lf 9076680872263355498518) (lf 8120868917) (lf 8120868917))) (node (node (lf 118208171548823) (lf 810727102260609040) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 115459526115354) (lf 8120901717) (lf 8120901717)) (node (lf 8389500989) (lf 115460666966066) (lf 8389500989) (lf 8389500989))) (node (node (lf 270367) (lf 810742495423397932) (lf 270367) (lf 270367)) (node (lf 499769) (lf 7527082324569524437036) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1108000967859552338) (lf 6376054815) (lf 6376054815)) (lf 3522833)) (node (node (lf 1532079) (lf 1080983764853276707) (lf 1532079) (lf 1532079)) (node (lf 114912455614601) (lf 9372026955618059157562) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1125990074983677966) (lf 7449976939) (lf 7449976939)) (lf 3408183))) (node (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 103366241173668) (lf 7896017195049270280216) (lf 103366241173668) (lf 103366241173668)) (node (lf 5704933397) (lf 1318926) (lf 5704933397) (lf 5704933397)) (node (lf 136905775538359) (lf 11945787418) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 84628054252200188107210772) (lf 711652306357305368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325107) (lf 6641602572536254922782) (lf 12819325107) (lf 12819325107)) (node (lf 1794139) (lf 11140382753) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 137452242026566) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413531813) (lf 819754092724666420) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9371864818334892130348) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 97865662087176) (lf 778321) (lf 778321)) (lf 3244315)) (node (node (lf 1433647) (lf 6862873421732043227152) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504204) (lf 9372026969911710318676) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091597) (lf 738672804676943892) (lf 139104396091597) (lf 139104396091597)) (lf 3547567))) (node (node (node (lf 26939175854093) (lf 3449251) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 7895918118056491204636) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 107762944606228) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259286072) (lf 7305712384087305895972) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1270064576834289691) (lf 783712101566103580) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107373) (lf 7527109338470707314718) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051474) (lf 13154656324) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 2105593)) (node (node (lf 12215189671) (lf 1135007169977540662) (lf 12215189671) (lf 12215189671)) (node (lf 116561924391109) (lf 8043618184630142189620) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 107756703088652) (lf 1777873) (lf 1777873)) (lf 3227941)) (node (node (lf 3288719401) (lf 6862900443329807499280) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 88519812956168) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826438324303) (lf 1125991174495322132) (lf 69826438324303) (lf 69826438324303)) (lf 3375437))) (node (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 7600842270470639566876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1157540563022135318) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140467) (lf 107763280150566) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044242358287) (lf 837756396606275614) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 8043744273325080887326) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 1157562556476244038) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 11342766245) (lf 963883575726948387) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 15838576652) (lf 15369543845) (lf 15369543845)) (lf 3391789)) (node (node (lf 11879653521) (lf 7527055287578597376016) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 10804690956) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991998988336) (lf 1108015258624950292) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408215)))) (node (node (node (node (lf 1188989886728962057) (lf 3342691) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3557187621) (lf 7600770210677578252312) (lf 3557187621) (lf 3557187621)) (node (lf 1522266157846519874) (lf 88520752545806) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 204517484953652) (lf 130851950936086) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 117658348617879) (lf 927820693310300176) (lf 117658348617879) (lf 117658348617879)) (node (lf 1531963) (lf 9371864809538799108124) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1157522971775352868) (lf 8120901657) (lf 8120901657)) (node (lf 139104127525053) (lf 137450899849266) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319071) (lf 1080958476085461027) (lf 1319071) (lf 1319071)) (node (lf 1056817) (lf 8043591158634331406380) (lf 1056817) (lf 1056817)) (node (lf 14967070935) (lf 1126029660020228204) (lf 14967070935) (lf 14967070935)) (lf 3293461)) (node (node (lf 59926403915789) (lf 1135039055815114787) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 9372062994310682837068) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1125991174495322126) (lf 1941613) (lf 1941613)) (lf 3359035))) (node (node (node (lf 1207006484530069517) (lf 3277173) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 65424767508519) (lf 9372026936926361485336) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330785989) (lf 129753177489422) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310421719) (lf 15838576666) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828750302635278472) (lf 900803493190197272) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 7895990176750040891422) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626341195859) (lf 1107976778603741222) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445881521099734106334) (lf 130855977467986) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125355869667493) (lf 981883680853491747) (lf 125355869667493) (lf 125355869667493)) (node (lf 2105505) (lf 9371765740242601426990) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 129751499767816) (lf 1056857) (lf 1056857)) (lf 3440925)) (node (node (lf 11142328850567662002214) (lf 5829873768000938803216) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1062970472298815684) (lf 9372026973210245202010) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590573) (lf 90162369609748) (lf 139104127590573) (lf 139104127590573)) (lf 3293509))) (node (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642841255) (lf 9297870667660967264284) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 2105364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056315) (lf 7748515306650433257508) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 918820090991108124) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 8043618172535514284062) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1157560357318737988) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 22542605918217) (lf 981886979388497978) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 213004) (lf 1712289) (lf 1712289)) (lf 3162407)) (node (node (lf 3288702993) (lf 6862945479326081286160) (lf 3288702993) (lf 3288702993)) (node (lf 1071978771065200838) (lf 88519813054472) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13503584176538449985582) (lf 1125997771565187092) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3490125))) (node (node (node (lf 1243039678521868309) (lf 3506559) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639543) (lf 8043591149838238384156) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 1157562553255018518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578857147) (lf 108862791794726) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52228882915343) (lf 981871586225446942) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 9371927861033094037534) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 15972810785) (lf 16980353237) (lf 16980353237)) (lf 3211529)) (node (node (lf 12416524455) (lf 1135020364117164099) (lf 12416524455) (lf 12416524455)) (node (lf 48933166964745) (lf 9372080996614564446262) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711983305) (lf 90162369560590) (lf 16711983305) (lf 16711983305)) (lf 3359023)) (node (node (lf 32439284441139) (lf 8043618164838932889616) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 90170758299660) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107217) (lf 7305649325995941199894) (lf 132507192107217) (lf 132507192107217)) (lf 3391835)))) (node (node (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (node (lf 3557072917) (lf 6862945483724127797272) (lf 3557072917) (lf 3557072917)) (node (lf 1089990970954121427) (lf 91268122460174) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440148023) (lf 11006148634) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117659959279767) (lf 981863889644052496) (lf 117659959279767) (lf 117659959279767)) (node (lf 67623924949019) (lf 8855419025868775440412) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 11006148641) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 129755526299716) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 1144008871808360492) (lf 303139) (lf 303139)) (node (lf 1564849) (lf 9371765739143089799212) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 945830694041518088) (lf 14967038159) (lf 14967038159)) (lf 3277079)) (node (node (lf 90673421238059478307602444) (lf 1135043453861691427) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270217) (lf 9371909873022863589454) (lf 14564270217) (lf 14564270217)) (node (lf 59930564993069) (lf 14093533198) (lf 59930564993069) (lf 59930564993069)) (lf 3522875))) (node (node (node (lf 43433863553039) (lf 3211639) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258023) (lf 6420178592157042720796) (lf 65424633258023) (lf 65424633258023)) (node (lf 118761551708356) (lf 137449758998542) (lf 118761551708356) (lf 118761551708356)) (node (lf 1144050661371822294) (lf 1062964968028782618) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 972878685320454280) (lf 981868287690563608) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 7600869293167915466782) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185298) (lf 11946696754) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445881518900173848766) (lf 135255768875116) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 30239724216359) (lf 1135006070465789987) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 7896134300734210031662) (lf 680003) (lf 680003)) (node (lf 1827033) (lf 8707809033486695284744) (lf 1827033) (lf 1827033)) (lf 3359007)) (node (node (lf 131403519221927) (lf 6862891436130552741904) (lf 131403519221927) (lf 131403519221927)) (node (lf 129757137707204) (lf 9372081028500401651824) (lf 129757137707204) (lf 129757137707204)) (node (lf 1080994217999302828) (lf 891802890870751252) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3227975))) (node (node (node (lf 82209907429036952849072136) (lf 3375485) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968418967) (lf 8043537106642709839900) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 88520752578582) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732002907) (lf 115459727441956) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 85837127663781805736280076) (lf 981870486713819164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9298010295745849426076) (lf 9371783745845017919518) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869853) (lf 13288611910) (lf 6241869853) (lf 6241869853)) (lf 3260675)) (node (node (lf 31338833158153) (lf 954875276826345507) (lf 31338833158153) (lf 31338833158153)) (node (lf 1468220762355195970) (lf 9371846809433940754486) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 194620672196642) (lf 1125990074983677964) (lf 194620672196642) (lf 194620672196642)) (lf 3309863)) (node (node (lf 7583703057) (lf 6641602564839673528336) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065200838) (lf 1157533965012746248) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203773255855) (lf 1126007667169984532) (lf 140203773255855) (lf 140203773255855)) (lf 3490127))) (node (node (node (lf 30238650343447) (lf 702640709056036880) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 7379535384781250838556) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 97867339808794) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663316666) (lf 129753513033766) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664369572614550765582) (lf 1134993975837745182) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 8043618178033072422952) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 16509747233) (lf 16980353181) (lf 16980353181)) (lf 3211535)) (node (node (lf 101716168319113) (lf 1117009263874179107) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 9298086856935755857978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712081577) (lf 10066509838) (lf 16712081577) (lf 16712081577)) (lf 3506479)) (node (node (lf 1378133375436873762) (lf 9371864802941729341456) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027448465) (lf 107760797122572) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 9224110709665224228886) (lf 16577880275) (lf 16577880275)) (lf 3375457))))) (node (node (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266796671155) (lf 6198808653873847435288) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399313) (lf 141301337702412) (lf 14027399313) (lf 14027399313)) (node (lf 1126035163082014898) (lf 97866601611286) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1252047979033067543) (lf 774698305241579536) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 8043618171436002656284) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1318938) (lf 8120901719) (lf 8120901719)) (node (lf 8389615709) (lf 9224434977634488516646) (lf 8389615709) (lf 8389615709))) (node (node (lf 122058542678175) (lf 981877083783626787) (lf 122058542678175) (lf 122058542678175)) (node (lf 516157) (lf 6715425585324827770924) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 16778272890) (lf 6376087583) (lf 6376087583)) (lf 3440913)) (node (node (lf 12550791341) (lf 1135024762163740739) (lf 12550791341) (lf 12550791341)) (node (lf 13490512069) (lf 9150566947541339553850) (lf 13490512069) (lf 13490512069)) (node (lf 131956697792680) (lf 945846087204503566) (lf 131956697792680) (lf 131956697792680)) (lf 3326259))) (node (node (node (lf 900812294652559497) (lf 3408241) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 846777897163571364) (lf 6715425574329711493144) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1744981) (lf 108862456250382) (lf 1744981) (lf 1744981)) (node (lf 1684415537855774774) (lf 11140382746) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 48929945329673) (lf 1143993478645571600) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107379) (lf 9372080982320913285148) (lf 12685107379) (lf 12685107379)) (node (lf 14564270233) (lf 801732003941990438) (lf 14564270233) (lf 14564270233)) (node (lf 69827243663455) (lf 129755660517446) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1315075283132653602) (lf 1080959575597105187) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548449) (lf 8043681230626878980140) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 7748371176069194350600) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 130304007577765) (lf 5756068777307456864272) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468941) (lf 9372062995410194464846) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788191944845393964) (lf 1071972167417741326) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3473729))) (node (node (node (lf 1216014783430770703) (lf 3375481) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93696104730989123407855654) (lf 7526983236581629083676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 90170758299668) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 8781397866791225835556) (lf 2039929) (lf 2039929))) (node (node (lf 1270046982769180699) (lf 1143997876692082712) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107757) (lf 7896026205547059920926) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 891820489163980868) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 9076861049233799479378) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 981884780365135907) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857246274) (lf 7896026217641687826484) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1810641) (lf 90162369560588) (lf 1810641) (lf 1810641)) (lf 3522847)) (node (node (lf 1071961176731410598) (lf 6198817656675055681552) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197523471) (lf 137449759055994) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 11140382740) (lf 69826572574799) (lf 69826572574799)) (lf 3457353))) (node (node (node (lf 936845490254913672) (lf 3506557) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 9076653869361651925142) (lf 6715398554930970476572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068499) (lf 1157533965952270358) (lf 135804653068499) (lf 135804653068499)) (node (lf 67627146502203) (lf 9076743930354720194596) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 120958896832669) (lf 810734798842003486) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228309023) (lf 8043708244528061857822) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1157554859894734918) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 97318121824421) (lf 1135019264605519939) (lf 97318121824421) (lf 97318121824421)) (node (lf 13826064583) (lf 9371873831031705026614) (lf 13826064583) (lf 13826064583)) (node (lf 1876133) (lf 13153894412) (lf 1876133) (lf 1876133)) (lf 3506473)) (node (node (lf 11879686313) (lf 8043555114444149587984) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1107974028146950152) (lf 7583965263) (lf 7583965263)) (node (lf 139654017433774) (lf 16509747220) (lf 139654017433774) (lf 139654017433774)) (lf 3293523)))) (node (node (node (node (lf 1188972293469110281) (lf 3228003) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 133053390700723) (lf 6420178589958019465240) (lf 133053390700723) (lf 133053390700723)) (node (lf 12470404365078758056002) (lf 141304022384652) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 8389304373) (lf 108861718052886) (lf 8389304373) (lf 8389304373))) (node (node (lf 118209782161559) (lf 819734301515366416) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416524441) (lf 9371783744745506291740) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 747687700647411745) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 129754318340146) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270365) (lf 918828887084204067) (lf 270365) (lf 270365)) (node (lf 499761) (lf 7600869300864496861228) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 1157560358258262098) (lf 8523604047) (lf 8523604047)) (lf 3178773)) (node (node (lf 12483674284) (lf 1117012562409111587) (lf 12483674284) (lf 12483674284)) (node (lf 14564270279) (lf 9372026963314640552008) (lf 14564270279) (lf 14564270279)) (node (lf 8255283307) (lf 11140382734) (lf 8255283307) (lf 8255283307)) (lf 3424567))) (node (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366442524836) (lf 9371765728147973521432) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973385285) (lf 1056782) (lf 5973385285) (lf 5973385285)) (node (lf 140204444672215) (lf 13153894426) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210760) (lf 711652308504789016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610995) (lf 6862963501421172195358) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978131) (lf 11141128230) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138711701987074490430) (lf 8707809067571555745862) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229502117) (lf 918833285130780707) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 9298140892434703007788) (lf 2105529) (lf 2105529)) (node (lf 1056863) (lf 107761266884616) (lf 1056863) (lf 1056863)) (lf 3277083)) (node (node (lf 26941189316623) (lf 7895891089861657165840) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 9372081013107238862932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 882787994900283412) (lf 139104396091565) (lf 139104396091565)) (lf 3178821))) (node (node (node (lf 44531361898509) (lf 3473785) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 8043492070646436053020) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 108862456250388) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130777) (lf 97867541135396) (lf 16712130777) (lf 16712130777))) (node (node (lf 15944730714125) (lf 810733699330375708) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 7600896314765679738910) (lf 16980091067) (lf 16980091067)) (node (lf 137453853442267) (lf 13154394180) (lf 137453853442267) (lf 137453853442267)) (lf 2105585)) (node (node (lf 12215238823) (lf 1144014369366499382) (lf 12215238823) (lf 12215238823)) (node (lf 125358017413317) (lf 7822338320538517733428) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105561) (lf 163852) (lf 2105561) (lf 2105561)) (lf 3260709)) (node (node (lf 3288719377) (lf 7526983229984559317008) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 88519813005320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 891810587452260372) (lf 69826438094895) (lf 69826438094895)) (lf 3391821))) (node (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 8043564128240474112028) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1062938032812687382) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140443) (lf 7748515307749944885286) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 34636696870935) (lf 927828389891694622) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 8855419026968287068190) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 14094180434) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 97318121824393) (lf 981897974504865827) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964805) (lf 9298239977124063477814) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 15972810764) (lf 16712081637) (lf 16712081637)) (lf 3457325)) (node (node (lf 16174686377) (lf 7822230214356251344912) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 17247141900) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323012656) (lf 738672804676976662) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3424599)))) (node (node (node (node (lf 92919001391241) (lf 3359083) (lf 92919001391241) (lf 92919001391241)) (node (lf 3557187605) (lf 7895918115857467949080) (lf 3557187605) (lf 3557187605)) (node (lf 120410953392339) (lf 10804740110) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419859607) (lf 927820693310562320) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 33539064487963) (lf 8043708243428550230044) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 882795697723179044) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606910172) (lf 8707809056576439468082) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319069) (lf 1135001672419213347) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 8855247897879028072492) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 1157562559160598638) (lf 14967070927) (lf 14967070927)) (lf 3326229)) (node (node (lf 11068316686594672459788) (lf 1135039055815114819) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14564270277) (lf 9372081008709192351820) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930667) (lf 11945787406) (lf 68727060930667) (lf 68727060930667)) (lf 3391803))) (node (node (node (lf 1207006484530167821) (lf 3309941) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 34638307680295) (lf 9372080980121890029592) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573217476) (lf 141303216979982) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204310421687) (lf 15972810778) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972865490711134344) (lf 918817891968114712) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548349) (lf 8043564129339985739806) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 1125991177113255974) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106302) (lf 135254024044626) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125356406538405) (lf 981883680853614644) (lf 125356406538405) (lf 125356406538405)) (node (lf 9445588753034933305504) (lf 8043618181331607306286) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056849) (lf 130851011411976) (lf 1056849) (lf 1056849)) (lf 3473693)) (node (node (lf 11142328850567662002190) (lf 6198808649475800924176) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120960239378628) (lf 9372063002007264231514) (lf 120960239378628) (lf 120960239378628)) (node (lf 139104127393965) (lf 213012) (lf 139104127393965) (lf 139104127393965)) (lf 3342661))) (node (node (node (lf 82208726765350394861289480) (lf 3219847) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015642841239) (lf 9371657643955939688476) (lf 105015642841239) (lf 105015642841239)) (node (lf 103366625961301253300994070) (lf 115459526115348) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827377979499) (lf 108862657576996) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 51129237069837) (lf 927827290380066844) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 8855274911780210950174) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1126007669787672644) (lf 6241869909) (lf 6241869909)) (lf 3219847)) (node (node (lf 26940786663433) (lf 1135009369000722467) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834058006599) (lf 9372080995515052818484) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 747687700647411724) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211559)) (node (node (lf 7583703085) (lf 7822176171160722800656) (lf 7583703085) (lf 7583703085)) (node (lf 122059751022790) (lf 747686057956655112) (lf 122059751022790) (lf 122059751022790)) (node (lf 140203907735759) (lf 13153894420) (lf 140203907735759) (lf 140203907735759)) (lf 3539277))) (node (node (node (lf 1243039680132481045) (lf 3539327) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639465) (lf 6863008536317934354460) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 90170758299674) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 7748524314949199642662) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52231030431771) (lf 981871586225709086) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9372026940224896368670) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 15973228654) (lf 14832803997) (lf 14832803997)) (lf 3293449)) (node (node (lf 11342766217) (lf 1144027563506122787) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 8043681238323460374586) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983273) (lf 97859890479118) (lf 16711983273) (lf 16711983273)) (lf 3408175)) (node (node (lf 11289668611578937106466) (lf 8043681215233716191248) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448525) (lf 141298250317836) (lf 14027448525) (lf 14027448525)) (node (lf 16175194321) (lf 90170020102166) (lf 16175194321) (lf 16175194321)) (lf 3490139)))) (node (node (node (node (lf 92369178460297) (lf 3244399) (lf 92369178460297) (lf 92369178460297)) (node (lf 93089501971846011145191444) (lf 8043537104443686584344) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119861130461395) (lf 141298384551950) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826975031351) (lf 945846087204503578) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 981863889644314640) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 9150566931048665137180) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368585) (lf 17248321572) (lf 14564368585) (lf 14564368585)) (node (lf 1153060608667254972) (lf 130855037943876) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 319523) (lf 918829986596020270) (lf 319523) (lf 319523)) (node (lf 1564833) (lf 7379535393577343860780) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 9126920200) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 11879686309) (lf 1135043453861691459) (lf 11879686309) (lf 11879686309)) (node (lf 7969930299079227113608) (lf 9298140911126400680014) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 15838576654) (lf 68727060930637) (lf 68727060930637)) (lf 3350935))) (node (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 6641539521041959993372) (lf 65424633258007) (lf 65424633258007)) (node (lf 120960574963908) (lf 141304022384654) (lf 120960574963908) (lf 120960574963908)) (node (lf 1144050661371822262) (lf 1126015363751493658) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 32437673631771) (lf 981868287690825752) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 7822230222052832739358) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955625000986) (lf 17248436274) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105473) (lf 137454792163436) (lf 2105473) (lf 2105473))) (node (node (lf 10846928735012546469922) (lf 1135006070465912884) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1613893) (lf 8043708253324154880046) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 90162369511436) (lf 1827025) (lf 1827025)) (lf 3408159)) (node (node (lf 12819226791) (lf 7379400270195359711248) (lf 12819226791) (lf 12819226791)) (node (lf 1062970472298815684) (lf 9372081032898448162936) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1135039063399170220) (lf 11006148628) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3260743))) (node (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015642742935) (lf 6641602571436743295004) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 738678859641421846) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732002875) (lf 129753378816036) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 85837127663781805736230924) (lf 981870486714081308) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 8043681222930297585694) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 17248600134) (lf 6241820749) (lf 6241820749)) (lf 3285391)) (node (node (lf 89462576903014139050622984) (lf 981896874993221667) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1468220762757849154) (lf 9371864823832450269238) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990885) (lf 11140382732) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 11879702701) (lf 6862963493724590800912) (lf 11879702701) (lf 11879702701)) (node (lf 130856783569094) (lf 10805641224) (lf 130856783569094) (lf 130856783569094)) (node (lf 139654084813006) (lf 13288128532) (lf 139654084813006) (lf 139654084813006)) (lf 3162451))) (node (node (node (lf 47830836387863) (lf 702640711203520528) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 7527109337371195686940) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 141299189956634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135045111048782010) (lf 130853024677926) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 122608365592727) (lf 1134993975838007326) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819226783) (lf 9372026945722454507560) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 16509837430) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 12416524453) (lf 1135023662652096547) (lf 12416524453) (lf 12416524453)) (node (lf 12101460473106039095304) (lf 9371873833230728282170) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16174882985) (lf 91262015455246) (lf 16174882985) (lf 16174882985)) (lf 3162419)) (node (node (lf 102816619602099) (lf 9371873810140984098832) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 108862456250380) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 7305658333195195957270) (lf 16577880243) (lf 16577880243)) (lf 3408225))))) (node (node (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 1089973376620331187) (lf 6862891440528599253016) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 141303082745868) (lf 16174948497) (lf 16174948497)) (node (lf 8389599317) (lf 107762206408726) (lf 8389599317) (lf 8389599317))) (node (node (lf 1252047979033116695) (lf 783705503086960656) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 8855274910680699322396) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 1056794) (lf 5973401625) (lf 5973401625)) (node (lf 68727732019261) (lf 107764085456946) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 999903581619609750) (lf 1134999473396146216) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 516153) (lf 6862999537914772619308) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 17249026170) (lf 6376054863) (lf 6376054863)) (lf 3457297)) (node (node (lf 1433773) (lf 1144031961552699427) (lf 1433773) (lf 1433773)) (node (lf 110514274869385) (lf 9298140900131284402234) (lf 110514274869385) (lf 110514274869385)) (node (lf 136354744303784) (lf 1071946878649925646) (lf 136354744303784) (lf 136354744303784)) (lf 3391797))) (node (node (node (lf 24740957921293) (lf 3441009) (lf 24740957921293) (lf 24740957921293)) (node (lf 103366442524850) (lf 7600869289869380583448) (lf 103366442524850) (lf 103366442524850)) (node (lf 5704933445) (lf 141300532297742) (lf 5704933445) (lf 5704933445)) (node (lf 140204444672243) (lf 1062940778772611098) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 48932092846101) (lf 702645107102547992) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393267) (lf 6862945487022662680606) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 882796797234806822) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747966) (lf 130855172161606) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1315079681179164706) (lf 1135002771931029550) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105533) (lf 8855337969871575646252) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 9224110701968642834440) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 130304812884133) (lf 5829855753602429288464) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802504260) (lf 9372081009808703979598) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091621) (lf 1108000964973576206) (lf 139104396091621) (lf 139104396091621)) (lf 3506497))) (node (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7600770212876601507868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 91270269943828) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147481) (lf 9076545771971115532324) (lf 8121147481) (lf 8121147481))) (node (node (lf 1270064574955225115) (lf 711654505380560924) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107741) (lf 8043600158137004769310) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 1157533969039278148) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 2105599)) (node (node (lf 100067236446375) (lf 1080963973643788342) (lf 100067236446375) (lf 100067236446375)) (node (lf 117111747322053) (lf 9371765743541136310324) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 91262015406092) (lf 2105565) (lf 2105565)) (lf 3178789)) (node (node (lf 1450033) (lf 6346391609265000529936) (lf 1450033) (lf 1450033)) (node (lf 61029271330831) (lf 88519812939784) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574767) (lf 945847186716147732) (lf 69826572574767) (lf 69826572574767)) (lf 3490121))) (node (node (node (lf 936845490254913672) (lf 3539325) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 9076626847213796245654) (lf 6862972507520915324956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 10805755926) (lf 122609976631447) (lf 122609976631447)) (node (lf 13946297033705294348346) (lf 9076870031144286797860) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120958896832669) (lf 819741998096760862) (lf 120958896832669) (lf 120958896832669)) (node (lf 8523341879) (lf 9298086841542593069086) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1157555959406379078) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 101716168335525) (lf 1144026463994478659) (lf 101716168335525) (lf 101716168335525)) (node (lf 14362935495) (lf 9371900852629469298742) (lf 14362935495) (lf 14362935495)) (node (lf 15906676933) (lf 13288128524) (lf 15906676933) (lf 15906676933)) (lf 3522857)) (node (node (lf 11879686289) (lf 8855211853688846254096) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 1125988426656464904) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 16778215444) (lf 1974385) (lf 1974385)) (lf 3342675)))) (node (node (node (node (lf 1188989885655154697) (lf 3260771) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 1522263958689046594) (lf 10804690958) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 204517485248596) (lf 115458787917846) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 118209782210711) (lf 837748700024881168) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 8043681221830785957916) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 747687706754334756) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180221) (lf 130853829984306) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270361) (lf 954857684640038947) (lf 270361) (lf 270361)) (node (lf 466993) (lf 7822230229749414133804) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 1157562557281550418) (lf 6375989279) (lf 6375989279)) (lf 3195157)) (node (node (lf 1417261) (lf 1135026961187029027) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9372081006510169096264) (lf 13490512009) (lf 13490512009)) (node (lf 8255299691) (lf 1062940778772611086) (lf 8255299691) (lf 8255299691)) (lf 3473719))) (node (node (node (lf 1206988891270283277) (lf 3539313) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1499191) (lf 8043618169236979400728) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 2105358) (lf 5704818709) (lf 5704818709)) (node (lf 140204444672183) (lf 13288128538) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107194376) (lf 756688304778575896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 8043555122140730982430) (lf 16845889723) (lf 16845889723)) (node (lf 51133398278171) (lf 17248337958) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578889967) (lf 9224317901636362715206) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 98967590600869) (lf 918833285130903604) (lf 98967590600869) (lf 98967590600869)) (node (lf 1450145) (lf 9372026947921477763116) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 108860778528776) (lf 761945) (lf 761945)) (lf 3375389)) (node (node (lf 61026049777679) (lf 8043465042451602014224) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 9371927891819419615318) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 10066509844) (lf 132507057627309) (lf 132507057627309)) (lf 3195205))) (node (node (node (lf 26939175854089) (lf 3506553) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669491) (lf 8855148809891132719132) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 270356) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130745) (lf 9076599815166644076580) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025429) (lf 837755296490479644) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058221) (lf 7822257243650597011486) (lf 12685058221) (lf 12685058221)) (node (lf 137453719216338) (lf 17248583748) (lf 137453719216338) (lf 137453719216338)) (lf 3162371)) (node (node (lf 1384489) (lf 918836583665786938) (lf 1384489) (lf 1384489)) (node (lf 125358554284229) (lf 9371864822732938641460) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777825) (lf 738672804676943884) (lf 1777825) (lf 1777825)) (lf 3309861)) (node (node (lf 7583703087) (lf 7895918111459421437968) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 141296371138568) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503521126143666798638) (lf 11945787412) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3440973))) (node (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655849) (lf 6862999529118679597084) (lf 3825655849) (lf 3825655849)) (node (lf 122609976533143) (lf 1157560354231730198) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067229403) (lf 8707745999584586399782) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 52228882915351) (lf 954849988058570782) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325111) (lf 9150566932148176764958) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 17248698450) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 11879653543) (lf 1080977167783411747) (lf 11879653543) (lf 11879653543)) (node (lf 40136939708425) (lf 9372026953419035902006) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175112393) (lf 16509747212) (lf 16175112393) (lf 16175112393)) (lf 3506477)) (node (node (lf 16174686353) (lf 7896026197850478526480) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 88520752545804) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132188794928) (lf 10066542614) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3539287)))) (node (node (node (node (lf 110511187435657) (lf 3457387) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661720085) (lf 8043492068447412797464) (lf 33538661720085) (lf 33538661720085)) (node (lf 133605092925651) (lf 90170758299662) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 137449020801046) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117659959230615) (lf 954842291477176336) (lf 117659959230615) (lf 117659959230615)) (node (lf 67624059232283) (lf 8043735265026314502172) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 891802896977936420) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606910140) (lf 108864805060676) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1319065) (lf 1135001672419401772) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9150395803058917769260) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 1157562559697469558) (lf 17114587355) (lf 17114587355)) (lf 3162391)) (node (node (lf 11068532865974057410596) (lf 1144046255204073507) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 119310502109321) (lf 8855401038958056620110) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 13153894414) (lf 68726792478797) (lf 68726792478797)) (lf 3473723))) (node (node (node (lf 25840603766799) (lf 3342709) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161715) (lf 6198817663272125448220) (lf 65425170161715) (lf 65425170161715)) (node (lf 990910679573217476) (lf 135250735710222) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135805995245751) (lf 16509747226) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878685320454294) (lf 927825091357073432) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124085) (lf 6715425577628246376478) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 1157562554328760358) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099733975230) (lf 137453047332946) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125356406571173) (lf 1080962874132160564) (lf 125356406571173) (lf 125356406571173)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 106390194915959185433296928) (lf 135249057988616) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490077)) (node (node (lf 11879702695) (lf 6420169578360718196752) (lf 11879702695) (lf 11879702695)) (node (lf 129756332400836) (lf 9298276037806919712880) (lf 129756332400836) (lf 129756332400836)) (node (lf 1135039063399366860) (lf 747687700647411732) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3162439))) (node (node (node (lf 82209907356971112272592904) (lf 3244411) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 6641584557038233780252) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 135250735710228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 8781541981979301953572) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85835946946058649289785356) (lf 927827290380328988) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091053) (lf 9150422816960100646942) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 13288128545) (lf 6241869901) (lf 6241869901)) (lf 3227907)) (node (node (lf 31338833174537) (lf 1144016568389681187) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664488512367419458) (lf 8043618185729653817398) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 876611) (lf 801730896981164044) (lf 876611) (lf 876611)) (lf 3227943)) (node (node (lf 3288670225) (lf 8043537100045640073232) (lf 3288670225) (lf 3288670225)) (node (lf 130855844044998) (lf 801729253485199368) (lf 130855844044998) (lf 130855844044998)) (node (lf 140203907735727) (lf 1071964470836232212) (lf 140203907735727) (lf 140203907735727)) (lf 3359055))) (node (node (node (lf 1243039680132513813) (lf 684626310546522128) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825639449) (lf 8043600157037493141532) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 90168610816026) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052860663513306) (lf 9076689888258703278118) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 86441664369572614550798358) (lf 1080950779503992862) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 6641602578033813061672) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 15972966510) (lf 16980353229) (lf 16980353229)) (lf 3178765)) (node (node (lf 97318121808009) (lf 1144027563506122819) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933166948361) (lf 8043699252721969889338) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369576617) (lf 163854) (lf 15369576617) (lf 15369576617)) (lf 3440943)) (node (node (lf 1378131176279400482) (lf 7600977371862391160848) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448521) (lf 91270269943820) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 7748371183765775745046) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3539291)))) (node (node (node (node (lf 109961364504713) (lf 3285391) (lf 109961364504713) (lf 109961364504713)) (node (lf 101716973740197) (lf 6641602569237720039448) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055269994707) (lf 97867339808782) (lf 133055269994707) (lf 133055269994707)) (node (lf 1684415537923154006) (lf 1071946878649925658) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 13745439023113) (lf 1134986279256350736) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751533025091634) (lf 9298140883638609985564) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885013) (lf 945846092506480676) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 135253084520516) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 927837185984806947) (lf 417827) (lf 417827)) (node (lf 2105535) (lf 8043618180232095678508) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 9126969352) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 12684992677) (lf 1144050653250650179) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 9371927887421373104206) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 15972810766) (lf 68727060930605) (lf 68727060930605)) (lf 3375425))) (node (node (node (lf 1215997190170869775) (lf 3277175) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 65425170161703) (lf 6715326497336932417564) (lf 65425170161703) (lf 65425170161703)) (node (lf 120960776315076) (lf 88520752545812) (lf 120960776315076) (lf 120960776315076)) (node (lf 1117028513516011702) (lf 7305658340891777351716) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50029859676187) (lf 1080947480969371672) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074925) (lf 7896017198347805163550) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961242) (lf 1157540564901183538) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 135255903092846) (lf 1056895) (lf 1056895))) (node (node (lf 1324083581899038754) (lf 1144013269854871604) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 46734412161093) (lf 9372026949020989390894) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 91262015356940) (lf 2105567) (lf 2105567)) (lf 3440927)) (node (node (lf 16040452263) (lf 7600761199080276983824) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 88519813898248) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 945846087204503572) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3293511))) (node (node (node (lf 96767761850504) (lf 3416479) (lf 96767761850504) (lf 96767761850504)) (node (lf 135801968320663) (lf 6862963500321660567580) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 738672810918182934) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727731871803) (lf 130852890460196) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12617777309) (lf 1134992876326117404) (lf 12617777309) (lf 12617777309)) (node (lf 4228341807) (lf 7600977379558972555294) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 945864784204152902) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 10920724719606218145828) (lf 1080976068271767587) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 118211393167559) (lf 7896134305132256542774) (lf 118211393167559) (lf 118211393167559)) (node (lf 1982692) (lf 1125991174495322124) (lf 1982692) (lf 1982692)) (lf 3375401)) (node (node (lf 11879702697) (lf 7379472327789397770256) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 945844441561317384) (lf 1712209) (lf 1712209)) (node (lf 139654084812974) (lf 14093533204) (lf 139654084812974) (lf 139654084812974)) (lf 3195219))) (node (node (node (lf 47832447000599) (lf 711647908310794256) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 7600896313666168111132) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 108862456250394) (lf 1777753) (lf 1777753)) (node (lf 1144052310303523002) (lf 135251071254566) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 104464343359638) (lf 1144001175226703902) (lf 104464343359638) (lf 104464343359638)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 17248993398) (lf 6376087639) (lf 6376087639)) (lf 3293455)) (node (node (lf 11342749833) (lf 1144030862041055299) (lf 11342749833) (lf 11342749833)) (node (lf 12101460473106039078920) (lf 8043735281518988918842) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711753897) (lf 747687700647411726) (lf 16711753897) (lf 16711753897)) (lf 3195187)) (node (node (lf 133602945179827) (lf 9372026932528314974224) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948557) (lf 141300532297740) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 91269531746326) (lf 16846315731) (lf 16846315731)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p32413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15342a3843e9e3f2d9c36386cd16de1b245b9834716ba16741cc8be096cf1b1c3658b710d922dcc2a685471e3e159c303843f16cd3e460ed83f30bdd2d9636386cb16e21b245b9854d0a8e181c5b2485d90be21727c7c18904193c7e36486c70d962dc45b9832d064e18245a38f1f04593e362a883330662019a7c5c74f0f671fe43d94f89868e3e1e36486c716e61b2c7c18b709f0b04ac1164f838c0e2d9a393c6ef0e4d3e061a087ad8ab61eb442988089eff15a42dc4f7d8a8e0ccc19380e69ef7157410647e388261b6e00087e3103e1b6a378c8530de13de623583689eef086c0944f758d9a1b242db44ef8d8e14842aa40e589de03927b9c2f302093dc60f2812b0305298e7b882bd0572298a7b8ca5f058a2a2a7b2c3fd1ec93d6e29f86c71eb53dbe18f853f0209038e08a80e29edb1afc26a86631ed314dc7b486a89ed714dc7888f6990d21fea7acc2f7028a3d6478d4f679eba1322506c03b007228327b2c34707393d8e24e84389ec314fc2a0833494470d1c27883b49427284c01b8a229ebf1e8418a4f5d883a107c2ff84cc9e933d2418a4f5b8bbe0f6a7acc2690bfa082a7abc5f90c753d562428f349ea71bbc4034f1b828a098238ccf1b0e31212637488489e6b14dc398885f0ff9035e79a80d69ea3217c3b54803822a13e407246ed8dda200c29b4f4f858a0eb627185a303360eb43b787d3900a1f4a7a6c76d1056218a7a5c3151e223d263cf886990d621a2394c7291e8f215438c478790be1e1a3f0c0cb0fc21cae41e872a9e8b158c1a74f43855a094c7a0c60104192fd60f282cf02562fce5fa8bf306693cfe2fc855e9e7b04ac79dc2cf04493ce62b0855e9e6f0b3c0f283348167045c05940ff822603fa79ac737062a1bb43d34f3389ee1a723f2c7e50e313cc6300855e8173045c05c4f2f82260bcc07f4f2d8eae3cae41e86fc9e271abc321479390d61e4a356c6bf0a1a1ab2788c6bf0d593c2e42f87309e0f1b142f68f05862a20a441587a49db320f442b4d098bfa157a3f4c86b0fd11f5e43587d699a73c7409f4c7d9016156a5b5c7590e37207c38d47bf8aa20ccc19880628dbb1b243638f290db91d763fc87be8dcb1b943ae49478eba0d7437287c08dbb04e436486c70a8e14fc36e85f90cee3c4c26446d58daa0ce43dc835c8dc30cec4a346dd8dc204e436686c90d8e151c29f8333065a0c7c1318b6b0aba17742ef86770cf20efc0d584ab0526041436e8d0918fa30842648ed918c6330e07580cb008a1ca437dc8550df51b7618f8b6b02720cb41318cc30a7e0c7c19981050dc21b24363855d0cf20a4c33b84ab0d9a177c0d585dd023a050c7838ed91a1a0cec36e8cd29db3154429f83d51a2311ac04d4143823a3c440a14b6b997a1b8436686c90d8e2dac33d82930bbe06ac67f8d09823a08ec7858ca299430ce408e86cd0d9616042c1836b029e0d6409f87bf0ff21d6a3c0c7810dbb1b745b6c6db00012dae2a3853f09922cce2ff855e928f0d74209880f8f721f9642a87de8dc31b243638ed90cf619dc2ae85f90bfe18043704747868a1b463d686d10d9f1b3c00046e1852633e418f8139065a098c08e86cd0d8e1b8465f8d0d0476328c3be877f0f021b4436a86dd0e8e1d5440787e51a122dac4a3894d0b8e050a3f2c6cd0d9216e478f818f1942084c09446e186760a4c67c811d16661f8c3f286dd0dc2203c3c18b6b16da32f4651c11d1e092db66618d111df63c7c6514b6b8b16156a599cb33197a08ec67f4b3386760a4c67c831f02720cb4131811d19fe2ccc207833b197a1b3436481fb0efe1b5441d86250c46181c77c85c316d92d9621c8b6696671b3436486c71e562dac30b8b6f16ca2dcc2e48b33030a16e458d859f19e13cae2a8853f07b11d4637287509e531804158867888230cec2084f279de61f7278fc6cd0d923c7a773c0011dce04a2386c8530e193b662a3853f1db21322064c0cd01913bbe08e8eee9e4b1fe43f24f238ab610444078f21903e1f8a78fc1a10b712dae36686cb0d8e2dc45b585c516c53c762ad875510aa202a669c33b0f021f8c2088efb084e328c2b58cd29e330cec20981fb1e2f1f943fc87829ddf06bc0a14ed982721b24363832d063e17fc33c82930562157c7898263197a3c647778f071e2e33fc08e86cd0d8e3c540fd8947129a1dfc67c85c71db13c1e11d8f069e3721543bf4f179e2e33e278ccecd19f233fc78a8f178b1615846784f15823a08ec77cc55b1df207ea789c6cb0d8e0cb418f863b0c7a11b41304f118eaa1b543bf81fa9e1f062409b4f0d819a01da785c1431e133b443bf41f783ee1dfc36a875502813c1e11c8c6e9e0b08ec0fd4f03901e156a780c77d1dff214c3a34efd9df63be42ad4efb842607e237bc8530ded3be64078ef7903e1e0236bc83d0dad2e9630d8ba49deb1b5c0004ef390a61eb2778c6cb0d8e11a431d4eef8aa214fc23583d906d13bb60a18ee39dc61d52775c55b10221b7e37086df00013ba60008ee78e8e214c3674ee586ba1ee4771c6d50da71b4c0004ee18ab60d7476fc80b1dbb21543dc46d98db23b6e406855a9db31b543aa81429daf18ec12d84749dab11ac2114ed3907a2032768c8550ea93b3e36686c7037e177a766c33919b93b2e08e814283eb047c0fa4ec9823e07da206c33b08193b1e1f781d90bd9) (ReplayFast.packedGroup 6 0x1af603386c90d8e1af42a885470bda17bc5d1859315fa331a5dcc14f0d9a1b2c36486c70aa2151c198832702c604842c18561077a06a45ca802b16612ece36386c90f7e28045c68bb1174e000c3658bbd00ce1af43b2882d0bda17045a0813902ea2bfc13d816097631b2436380670666154419883f31757018c5004ba780ce1b2436381d903b62bfc00c8a0097471b2436385510a7e17041e283db174d2e3636586cd0b1205fc5c5c5810ac62d6a5a0c5510a7e0cc418f8b40971305fc5adc6c90d8e1b2c5de854d0a8e0cb4193822d087e2d543058bac96830f6c0e286c90d8e2e9c0338b410b922d6a5b9cbdb00922ffa5adc6c90d8e2e9c3668b410bc600ec61a4b53900a1c225a7c1db07e6016259fc6cb0d8e18ea597c4d707512bf61d183bd17292bd613d827d15fe006c51a49f188d6024a1d6c6cd0d920eb44f84aa3870e0d3239bc8050e6d2a8619b8f80951b1b345ad4a55870e008a4ffc9ff15422a340618a5493ff27fc56d80bf17111d161a383bc8ddf1bbc3a24a339e0a17ba4ffc0c1017a2bca033c6cd0d8e151c199832700ce039c5514637870e007a1d6c5bd169e301a033c6cd0d8e0eb45d580671911088e086863680cf019c03c86cd0d8e153429f8333065a0c7c0818af5017a02fc5c5822317651cc6245810d04fa01ac31bc0af0e620362111c223016e28ca111c6c70d9a0c7c29f806700f20ccc0818af50d922eec3658bb90a9a151c03e807b17621ba420a84770c6e157c304843516a615ac0fe82228f43105421b406780ce1b2436386cd17761b2c5dc832d064e18241168b5280cf1b2436687a10ad216dc36686c70d922eec3658bb90c0e2eac7d080668f4315442a383b90f4227c436686c70d922eec3658bb90a9a151c19683270c122d4c21c82270c0627fc6038683169e30340c4867893ff1b34363855106660cc40148f9e8f431b2436386cd17761b2c5dc860717551dae2b583508dcf15ac1a740678d921b1c3668bbb0d962ee45b980670c122d4a033c12100ce1b9c3b586c70d9a04ac59786c90d8e1b345dd82c70aa20ccc198806313fe009c0e98194875b1b1c36686c917761b2c3038bb880cf1b2436386cd17760b1c08686cb177215442a6854706660cc438f8fa316a61e84519849304fa02b4055800300d6019c5d589ff000a001c57e8b8d14f204840958b2f004e10fc0e9833d068e27c41f683ac8f431534199832d016e1b1c36586cd0aa20ccc19887a113fe019c00a80170b111e8636386cb0d9a2ee47d28bb10f4209ec7d38afc8f431b1c3668fa517621e8408686c90d8e1b345dd82c70d7a2cfc18a87fd1f4e0ccc196854d0176011c01086c70d961b345dc84850d922eec273810d0d7a154429f8fa915ea142c29b83ed07ce27c45d18f8f070e0f527d4c6cd0d8e14fc19980890dd20b747b98b8a9f4f0ccc196854d01761b1c36586cd177212143fe86c91776139c08686bd00362e341f885370a163dbc57a4fa58d8e1b343d086c917760b1c08686cb17721af4045808d15ea1ba413982e5062a1b1c366855106660cc459f8f9e9f471b1c36686cb17721b243048bba9f430d1c7c74b3f8d9a1b1c0e981cd165e061c59f4f9f80c627fa7c3c10f09ce01a47c3476390561d8a78fc10f1e3d3e7618a80ad0f461c8642587209f371e8c18a4f998ac616027adc6cd0d8e15447ad85e29f2f043c057805d1f2b1c8442587048f231bbc3c8478990d61e2279acf3501b53e3e2a8854707693e364278725900a1c927c4c08d01713e1e16380dc9f071cec3fd4f758a6e1c1e390884b0ffd1bae37587068e7721ac39d4f1f815e1cc406e4ee98c4a1dfc41dc85510753b7e14d8ef89927046c08f8c9297271b2c36384710c7507de08e81f6969f1b3436486c7169e2e4c5dd4be182363ba40934b938b422cc25c8c6c90d8e1b345dd855106660cc4193806703522804598802b0b42301a5a7c6cd0d8e2d3a5b9c6cd0d9616225a7c59d0b462cba595c6cd0d9615442a6839d0b01088e196832704452c6e1cc834c95271b3436581750b0527c65a78b1b0d9a1b1c5c886c9172a0c9c19881a916561efc4f849fb8dde1c2a4f8c9fb13e23df4549435786ae3b7c2ad4b718c02089a5adc6cb0b052d3e36385650d961b342a38333064e039c54985830d8e2d6c5a78b1b0d922e543668b910aa20ccc198812b02fe2cac03389f113f52dbe2b286cd0d9605ac2c14b5b8d961b1c5c986c90c122e525a3c23b0dd12026404855a963715847ba47318e62217c38f48298dd620a253cc32d064e08b24f8c59f004e301a3e2c82b0f891ba636686cb0d921b1c35e854d0a8e2dcc5b78b7114f22d6c1f7848f1f0e2d1c58d81d50b3e17bc41386e90f8627c45b2cb6506fd2d9e090822c96cb0cf421f4a2d8dde1d9a4f8c6c716ca28b453c8b5b0006001c7c689f096cb2d9c5a3c6c70d962dc43648b73065a0c9c3048b4716ca089c3018f8e96cf3e1c36386cb16e21b245b9854d0a8e0ccc19683270c122d1c21f822d0176158c5aec17f026529e63638f1f16ba2f84001855106660cc403389f10d8e1b345b786c916e616745b38c07005229e278fcb670aa2151c7c483bc94f33df453c4be196ce1b1c3668b6f0d922dcc2a8854717c216745ae8f871e3e0eca5f0c6c70d962dc43648b7317c23e0a7c9cef30f6d2f865b38be10732)) (q (ReplayFast.packedGroup 6 0x154429f833101320f6c3348c2719ce33ac67486a101ce0d645498065158a2dcc4fe47738a8e14fc6e6466981322dbc3348c9319c20cb418f877304ca345c59687bf0882202c68347bf80ce15342a387bf0aba158c3aa47bf8666153429f832d063e2a4c0828c0c8ee714fc04c83330a9a0cb418f8773029605d405d87be90170ce42c78ee08ba7163c2e947738a7e154467083db0a9a11ec5968b628cd3019c301853f013215342a3855f0ac619a412b847b0eab10fc20f466980ce180c04c8b6f065a0c9c5e743598ac21a0c672409999c2154429f83d301322d1c5628d071016151c26640998a8e14fc26680670c06157c2b1854d0a8e02620fdc86b0ee5026621f842080cf1b2436385470a7e019c04c85f91735026666e853f0a8e132467081fb00ce30d468b8b2d0aa214fc1e9854d08e61b3436586c90d8e0ccc18f86770aba04145cc8583152602640a2866916750266199854d065a02ec04c41fb80ce194c36e8cae80cf3374033875518722dbc6498ce10d961b1c0fd825f0c8211045968b9e83f7151c29f84c70aa2338403383db18721b3436586c70a9a0cb418f84750c7619042ae85810b060dac78d81fb1a2a343c6398b2d089a2cea0fdc6cb0d8e153429f84750c8215441ed8c39174a33e45968b3b13ee0d6414987b910aa1dfc0fd8cbf089a318a3aac06719c2203468a8cb7187a2cb43aa480d863e019c61c832716f51d560d78c6e83f7047c11781fa80cf019c3aa8b6f19263384596880d180e2e7a406cce1165a151c29f84c70aa20f6c405c327063e0acc4fb475580ce338467c8b971a0d019e670831f0662071429f855107b6153423980671a2a301c5968b3a80cf345c2a3853f098e154467083d30a9a11cc5d28caf175e163c08e80670ab519a676b8cfe80cf202c42a87550cd227dc5b480671d962ed467f4669901a20f442b858f05262da45d986689dbf047c78c4c398d961b1c2a6853f18713b5e2258cee973314fc2a68473065a0c7c1328b6399fe2d8c36586c717312dee1598b7a972f153429f847306662ebc5cb82571ede026a5d7c5470a7e194c26386c719fe2da43508bae8dbb1b746834dcd899a108a5bdc5470a7e194c263855119c20f4c4fb8b2d958a30ba4fbc9f716f62cb268bcce119f12cb636486c716593436301855e99c31b343638cd38aa214fc1ea85dc998f3b743bf4ca196b20a4c0a14c6f9942157436586c70c7a18ec1178441128d1bfe3fc86fe98d711441ae4c398bfa3b5c31e4c1181d6304261ac6c90d8e3ca25d2c339067633825b1c6cb0d8e2d8c5d286e896c7185c30e8b6298430ce41ae8c1d8c461ef441fc81f107d04a608d812890b3207c42c4c1189722baa5cdc4c90ced2e665cc8b9a939f00ec01e89ce980f33ac6038d16958b2b1467c4c0d8176024a562c3c519b927be4f780371589301e2258d0e97ff047c0fd4bf586720d625b4ccef097232225a3cb4718792d665ac8b7b16d12ed636586c70d42186c5da4b698d921ba45ac865916d12fb62c58f028f772f6c3dd49478672251c7654bdb907a20725e7c22d04111b6636c88569793047c77c4bbb823e3b7a5cbcb97179e33a25cbcbc917752cee36686c7172e2cea5cccb5f0c322e625e7cce1089e31925e4c44b08a231aa5dec25701352eee686844d18dd2d1e18f832d04c630d460e8c3918421a845a34b9f86723b925cecf1d0281174e35085d2972f2e6c2e38b969037215440d48139026156a5bec44106b92d6636486e916ae195c5ac4b7b8cc6197c0734b2d93ee2e7c32c8b9c93ef1b243638b7916fa195c5bd49eb963e196459640678b9a172403349cd93d627dc01e89cc977304746694bb38d4233fa37ec03900762ad236bc0eb008a000436b86fc976304340358279015d2eb600381d3004e3e5a5d5c1e700c52e9e28b86ba9747101c0f78064972b0b6434d4b9187ea0f525c7c3fd09d615522f6c6c50bd9041e08b808b020d2e362028062971713cc34c4b898d920a2c3284b5b8bfa108a5aac2c70d192c6e2b18b1a9683159c1a64b3f8ace0d42598c5390a7a0ee2595c4970a360fdc2aa4aff8a6e3e0c07d4afd821a0aec06080d895eb121c03e80aa954b0434161802701b92a36109821b1b991c1e13e84930a6e1c1c0554a35893602da500c34b069e159c1dc47678d9a1b2c35ec3851f31039e07386bd0ece0e145ad47bf820a02423b3c6cb01ce1b345c5470b8bf62cfa384c27b02c5039e36486c7066615441988bab0d7a039c1c780e7008e05fc01043ad8bf63bc2073c6c70d920ccc196854d017628d40908547064e039c3b38aa500d601a45d68b55087e15ac1d68027166204ac54643ad867a1b2436386cb177a019c196831f17921c2c0028b8f15fe0d1c5fa83ac8d7b1b2436383330aa215342a38331065a0c9c35e8065140202ec0738a35154a1d9c0358709175a1efc7b28b9516de00a45a083ad030e3d6a3dfc7bf0ad61b3436585808f7f154435e86cd0d9615341ce87bf0aca16023dfc5510d921b1c2a38b2b0ac20ef45c88b948ecf2fb45e7804918211c2e24983f303b60444003805d06fe1c2c3d587c88e131b2436383330a8e0cb419380e7045a2a940348b548d7b1b2436386cb177a2e3457a8b8d174e0e645d886c70d921efc500811100062ecc402870900b6017435e882f0f561d9c5dc8b8915fd) (ReplayFast.packedGroup 6 0xd727ecc0eb00893f5e132814a9fab11045064fd38f062ffa7e8c1af027d3f3e213840c9f9b1eb41a14fcb8ad2157a7e4c11f0ab53f1e08e8eda9f8b154429f83d906c93f0e3d983409f83170c2ad464188e219027dfcf1708213ef609287498e923b440a04fbb9dc605027dcc82910e13ede0b481489f6b176c35d4fb382221ff43fd86eb0e42016c18780ae9f63150c29d84a109363d9a7d7c4e909993eb617e81049f57006c14680ba9f53127424a83609f4f0dac2c24fa583562e327d1c44b06b9331e6638ec89f431d6c09f4f9f8a420f4a7ccc49b01753e46117814a9f1f05ac0a54f83847605027bbc24102813dce212841e8f331f6c3cc4f71847a2ffa7b7c2cf03ba0cd27b6c67f0cf213b47724c05980a300c19a4f65884e184a7adc23b1d912ec6300822117613d6625080b69ea707a42fb4d0f847605040a78d0e9e9320fc3ac4d0f9a1e04d279ec44b06b53cde0b581489e673d243554f298aca05fc1c785849e37103c1b5844106cd3c66220835c9e0b11ac7bc836707ee0d9c68b838d1b993c062ff8421083e116c6e64efb8cfa19e417d8afc9df319fc33b82cd0d393bc626a83449dcb0b4c34e4ee1850a1942135c3cf07120d92133c26b0632099a222c36d088a0d6a76bc1ab1d953b4e2b18ecd870a0d32763c28f0ca137ce0c086509b9b130c26285549b7319f434e83170d75345e2ff84228da31b441a04d158eba0d720b9c17304a2052a687c20f1d9133ae1ff85f699d306ec0b7814899cf10ac2074ce58ca2160a670c23d187933761cc8f44997f09f41eb4cb987020d9265bc38506c932660a98124992709047654c818e860c52639c84910dd08fe3008c62846708fc11983d68fb31f643fe4c6f870a0d9a632c4990ca1318e2b1855e987b084c7644c3986d610941a74c2790d61aaa606c14f0295215642a855a980f0d6c407c80f081d2f3e04f80850e362db25dac6df17671e0c7644bb1854e082a5d7c2151d912eb6335855e9757157409b4ba78ad604da5d2c4fb05b2038a5d1c8010ef92e6e3c28ec897330dac1ad4b9786de0d6a5cac44b089e37ca5c8c427085636e25c6c22f02992e2e0a7814896fb3c943a74b7b84222d3a5b9c42b042a2d8e2078f171d9100ce0248ef50df200ca5aac213169f3b245a3cf0102512bd630082570419284e3b58e6e941b109c207486b8dda21ca42fc33b00012156792840e90a71b4c425cedd06b520f62078f270689187e34f861e906717ac418c8290ff9035e08680d690570b8c7b6481f87e22eb2383c10f0e0d20661408f588e6313843984817941a284a40ac48d176120160878af48ff31b045aa47f5850e3cda3d5c2811e350d1619b83448c971b0c32540db821a036a06cc10d01b1037608680dc8d531afc35446ab8d7e1aaa353c6bf0d4d0156088805480af044402b4343866e0d0a1a0c3370681049608d812486b70ce41ad41278236049a02ec11100b9016608880588bd31b142f445ef8d8a17ba057c10f015d02ae08780aa8153043c05440ad821e02b2346c6c10d1917ae36285ea8f371eac3cd47718f561dc239cc7ab0e711f6e40287f48f8f20143ed479d900a1f1a3a1c8050e8500063ce80008f0b1e743c2471d8f3a1c7238ac79d0e291c4e3fc87128deb1fe437a47ff90561ffa3ecc82b0fb11f4641587d08ef320ac3bc476d90561db23f6c84b0fd91f0e42587c28f1b212c3c647f390be1fca3e6c85f0f991e5642f87948b2321ac2c847f190d61fc2408c81f10651cb640f872c8e23207c3884807907a206237cc83d0df11bce42a86f29003214c4184591902a16423ffc8170b21156e408855a8a6f201c29b47fd900214da3fdc7ff0a6d1e9e3fe85368f4b1fec29b43158f4e0c52371c7a5062900063718000881f0cec20744138676104a07bc10b01ed03e608580f880b7044402d4b3b823e3bea0fcc11f03f1050608e8140827b047409e413f823a04fa1aec33906b903ee08580fa820f147c0834b2d8a2a2e4257ec6c7174d2b163648b8a95771b245ca4a9382322eaa51ac1191719288e08b8a3493fb04445a749f789b62bf242bc6c51f21207608d8f76901b12747b240e5822a0392405c1131ee51efe1438f708f730ff451147a98d923cca3d1c2871e79018608c806080bf046402f406582320192031c11900c5038608a80e081bf045406f41038226040a2fbc6cd0bed1e7e3628ec68177045c05d40b5822e02d205bc117016d1a76364869c8d771b1c35d46518d961942080c1130201041608981048d731b1c35c46b78d8e1ada35ac6c70d691ace36386b28d371b2434d46998d921a6234bc6c90d2d1a5636486948ec304645d1475582c21c2e18a87a30a9b212c3b043dd8d0219f21ebc3150a6e3d4c3d443598f3e0c52199c3150f561ea2193c55b1da6207204cc3dd0a7a0f5a033c3330aa214fc1968327063e338403380990bf61c2c2368359186a157c2b2810307a608942a68c651972320464c8c2701d6084c5628aba8a9b019c1ac80990bf6157c2b08d170662338461a870b0aca324c76684410a9919a60d783c50dad15365968ee086b3019c04c85fb0abe158c2a685470a7e10fc26684208133337404c8c3500ce17fc2af856519263b34670856119f22cb41988c7d10aa1ee45be80670bfe157c2b1854d0a8e1d52198c58b19e1026667086c70666))) (q (q (ReplayFast.packedGroup 6 0x47c08e8e688f2f065c3b6879687770fd41ec43b7877615141db490d9226257c486859f12c5244e48985a10b3a2452489c9130b46264a65ec5210d7132be3c68f9a99430dbc1a04c7b8a423ed262ec28d0121316e04f8012989312947d54c45836e07b40a4470b8236047400282790e16057261fc1750291304e2038bf983de018a3fac4970fe92fce47d865911fd023e17c808f0a3e040a5ebc51902092f5617c852301320f6408183f7011e0d9a5e6c11b023e39325e5c1bf179631a417c81049797148c29285e485970794165822a942b10bc1a148d582d6161a453c41110f71c543f34877823e21dc08e8ca5142a2fbc5eb811502322fe46248c1f114e31ea43bc87b0662046c08e8877179a304c5e58c3e90ef0cac0898115064a0cbc18e811b10ee2fbc6228c75182e2fcc07580cd118d21ee2a08119022604542a98117023a311c60c8c7917ee033443d88c7009203ac01c8bd518c2235400f809306be0f5261fcc5d17a22fbe08c8117195d2f365fb833117dd2f2e08c8115023a012443d88ab066230fc0668c5a915731e40668c46914f0334024887a90ef046408b88a718822f4c60a8bf1013e012443b48a7822a045c4558be91796303c066809f114d22ae089811501d6231c4558bc7019a2f32455c113022e03ac4558ca1013e2faa198c113022e0cc2657c1690039328608c811301d6012443f4c918562132a518c39f06891b8622686e0942b047c08d8c90935b04640898117146226b401c8a14993b180c20f4c898b7216ec16984f70d3131a60df814c8ab315642ab86d298a7147c0804c35810e0d7438e87c08c771abc31d4c2f8c02082a5dbc60104112e8608e82391f752e76770862b1e712e4e3188ee0971f11b42fd841e96df3d440cc4b69811202da5acc51d05f618e435b4b39894e0a4405d4b37894e02da2bbc5770abd2be605b80bb163610ec21f846d0bf613a42114a5788e20da250cca1915f201ac52b4b2b8be21782557c4eb09e21082556c5f10b75019e0338f6e9543019c7824a7980ce3c0241ec0671b991fd60338b8e8f5b019c595455580ce1fd219ac0670aa908ae0338334845308ac19082288ecf250457846e9817e2a2a36ecb371672195c59a46cd9e4a20d2365c3431f16049a364c14f02691b1e19b8eea8c8314441768f688aa30bb43554547884e20f229fc51105da0f5a130c26106890eb643486aa865b2a4457080bd16ed0c7e51c8aaf01822ab2130c11b0f59081e08e8b9c81cf08e4764406780ce1d9c6678337040e2dbc64e811b01ce1b34365858106d6160c0a78fe319e20c7c7f986c904c2156c3a887b3024a049c1a083430b42168c3058bb6863f3b3c1034261866e204a103ccaf0dba081c65e8067195e0cb418f8261075a33fc131823b0dd10986617820704c21b34363853f0c82177a29fc067185e081c1308cbd195e154429f832d063e33e41ec81af06d2151c3b9c47104c519060338cbd195e06ac2a3822f02860a6c64445478a8e194c29f84c70c8233fc11d8ca08c831b2c363864084c332f43298caf0d9a1b1c2a3853f065a0c7c634826104721ba42638b5905262ffc3bf8ed11dde33e476b85de8dd31ba47f18cf10b1a019c08e86cd0d921b1c1d68cff0d4233e42ef81ab1d96050c7688659129631f2103ccaf01ce34343b98547186a14fc2638d071fc633c4364831f020a32245b482071efa1a0c4a0cb87017a2a7a3b9cc351a0e33bc19d8fe319e216341498b690d06199c76c8fc6840f3f8c67886cd0d9215442a38aed15e216741dc8ae081cf1b34363855d01ce17742ef83bf0356081c67f8773172630bc63489411e563f64644494181ce3b3c657811d0d8e1b242ae8aa10cf2341c1038cff0ee60eb4677833b1fc633c42c68eda8ee71b343638cd301cd081e0738ecf01ce1b1c36686c90aba2a8433c8d070c2a3f8c678858d0bbe06ac196831f195e04741038cbd04c608ec3748ecb1da231f44a586591281081e65780e70d8e1b3408e86c90aba2a8433c8d071fc633c42c685df03561dcc677833b10261b94765822f0aca29e410347738d8e019c18f86c90aba2a8433c8615065a3dec134846b0ee52a8636386cd01ce062c2ef43b38df6010a073cfc50aee039a198c2570121039e7f480e70766168467c85651fc60cc464e811b0ac6333c19b88130ea2207462943b399f22a842b28fe306621b3436586c90aa2151c64e811b0ac616241d98ccf06d625947c040e78aa214fc36486cd1542039c1ec8ba0975321243fd40e799f20efc03386cd0d922a8407385c5132a0d941b58563199e3f345d4842f18a53f362b28c9d199e046c7f18cf906623f32550c5630aca32746678fe302363fa467c83310d9a1b2c2c4836b1542168c19b811b102620243a88ef3025218341a14327864e174a800c42706853ffe7818ffd9dee3b227fdc59b06891ca607580cb0e52021a78ec11d1e3a3bba7fccad1158601fc5084adb8cae2b6a7fbc68b07ad3f362128fcc9feb10941a143578c2e0d5a7f9c58b19f13fc630a86a89fdf0b141eb4fed82d2008a79ac10d058600b479a4feb81ee1bbc29b4fe99fc633c27e2cfc500cd3f9e0b481329fc73f8c3b380669fcb086c0934fe38d9a1b242a885470ac20ed42db4fbf9f7e07e27f0c22f041e08227efc22f1d913f7608d8fcc9f733ee42f54fdb901e) (ReplayFast.packedGroup 6 0x12c608c811708ae15fc00e44578232045c00f4247804a00145f340578a9e0cac32886810226045452686dd00a6045c313862f0c5a29dc04a807b0cfa31c2029c541022604541928549063a045c329869b00ae1adc123862f0c5a025402986870dba115c05e8941153212c453b44578226045c04a8549064a194c34d8af1158e2bac03f84568d0f044c08b80950a920c94329869b15a62e1c5c08b570963020422bc68318d9014e3298541063a1adc30a86b90a920c9434d81130212045c25884b9096e285c50386e90d82014c05f8a651ff22b4424387fb0fda115a029c6c10226045c04a81190212045452089bb14ea2a0c03d827105ca121c22b8c6d0fde1fa4343872706b21e9402980ac942f044c08a8fb2848f015c2a483250ca61a6c0898115048e285c7d9c0c30182197c5294a178ca6150418e86b70c2a1ae408c81151752285c53280bf13760fcc1f38a870baa29fa50bca17140d338e08c81131396076c56a4ba98226045456b80bf15111ba608981150dd1299608c811313960fcc1f38ad50baa2b32503c113022a045c50380bf1421285e25b84b1021219524a9c9fd019a02aa1abc1190212045408b8a85153e2a744e08a0915360a5c14c86c104fa076c1f98333105e1a0c2f542478ca6150418e80570d6e185435c8549064a1a6c089811506ae0a6c14b829912a6091c4f5ca9d017a2bba123c6dd0c2a046408481150d8609f4249864b108a2134428878910520ccc4f58655142e02f4287850b01de270454a8a99048e07342ed863914c9285e2e08119022627447ca81cd15da175c55a49eb8b82046408989eb017a27447ca83e715da175457249eb8b82046408a89c11f2a0f9c54d85d51529254e2a483250ca61a6c0898115109e1a1454f484f817a139c57846dd8226045408b8a17017a282232ac6c304fa124c5d4864a86af170408c81130212045408b8ad313e62e1c5428a2f170a1b04273827d0926192c426884f10523e545c185d516f2143c1f386ec80af152419286530d3604640898109022a154c08b89ff0d7e41548298ad313e62e1c5428a2f0a22139c82c835703a6076c0eb81cd13d62e0c57d86dd1ea615ec2be85d9170a2dd45bc8493000e0fc401c87fd1f661bac066805686af04545428549064a194c34d8b8709ce0b1c0898ad30a220bb408b8a2f023227cc35f810920b60c5419988751e2241745c18357170a15e45ba83f109220f5a1abc115150a152419286530d362e1c273865502262b4c2888117145e04644f989530d7e21dc084861709262e0437683f107ce1a0c5ba835716f20d7c671505d82120ccc41781191f2a27ca82dc11315a6144408b8a2f023227cc35f810904f209f457d8b850af62e0c1f9857f0bda2dd441684910dd941662a483250ca61a6c089811513fe415482985410aa60cbc2e085f7170617141ec8b78a0af016c37586e2990301ec1388c8101f5415608981150cc619643b350538226045432b86e98dd22b62828c5410aa60f62827c5fd0419413613f8268a097112c6734daba0821f045fa4d739ae636aa824c2a50415031e39580c6a08f0a24822c4a10175410e24185070a6d410608e8000a07f0d9c1fb8368a07b046c40e821b0ab616662cc8612a07717e433f5039820e126c0458319016d40de5b687111dee01dc81ac0c103f140ce1c38366a063149435b4ed789d61b9c1fe8ed6a05f10a4208502d8e221d32130c33704c13c8e19d8f22a0570e142b18584a053064c09247738656044c18e811701221dcc04950278d5e1772812c1bf0bc1408e226823916e540861b5814f0b0d407e2a9854918c6157c2b083bca03b046408b801ca0371a0c217821b0c2527c6089811713e140662fd855ea02f1c847cd50158a220bb407c47818f022ffa036cef31dfe0d0c0368126978f046408b814f000a00945e347a18a9e15243d050138c020a9c33c501182e2247c012500f87f625ba806c28704fe052a805c3370dbd402625c8412a00f0e3c1b24db38b061614251828b0ca217f41134d739ae603ac6d9500584120b241064f9583b60fcc2f6447d84fa124c0568f9500b511e623e853b08f1400e24b84729fe70cdc74b4fed8c063fb41068fe99e5e0bcc08284671fd13fb630182f9011e04147f4c51908453f8e25c84109fb3127424a83669f9b133c266851508c60da20d3c5390a8a0f620d2c1a7034a08aa7e3c4271e4f103c79383429f8b0bec28e86390d753ed61698ac49f571bc4008425d84ba05327c5c44d081d3e0638a87b49efb13ec0714bcd8ad604d2471c8e3123f0a0c0a548e3803a28d47f648938d2e1a7429c84ed0d7619fa443c3010a4a041243fc88711da238c43f4887923e221c01e8892923f00dc471891e9227244c7b78bcc9ef706f41154f6f82d6159409981871e6d3da60d085690b7525be0f0806292531964331898e924b24a47b489250b9a25ba7b4c5c70b8a247a4cbc5170cea1ada494c975132e17244944f058946127c3734f018d3a19ea76dc5211db30bec35b4ed78a260cd424b84950dcd1fd628987f49d9f06842b485be9b9b147c7d648e3807600e44714d078d06184a67fc137050e04ca67cc49508f533c60b48cce99df00e4063489f8d06245446f8027113d334e2788334999f04cc1678134932711c404b495f8ad2067c1918317031a04cc0b581c49227)) (q (ReplayFast.packedGroup 6 0x272c5038053064a154c2a485e703b61a7437487f90b3a167c565831f09622b3c3208ab904ee2a7c3a28ac88c830c942a98549065e06a41de856502560d1c2c244b1822604644e58325065e183455c81a9024204ac553800504f2058a123c69d15b104f62a483250d3a046408a8057017e26ec1238a8707e6076c089864113fe1afc09e8505140e014c08486e90cf6136468984b1175209f42498ff68963046408a89bb09622f9c003800514f615fc52c46498d5621c441485ec848f044c08a864113fe1afc09e811900ae02fc4dd8505140e014c2a9832f022e17dc2e08b710d561ba433d887310ea13646898649175215ec2bc824714b1192608c81151376042413e84930dda1a2c1f3833314fe07342ec8a668c8304f408c811500ae02fc4dd850500a6153c19581090aa60cbc3208a870bee1e4c2ea8b7114ce29fc34d86e9039a00dc1f38c3318761b043578c370ca22ea432386491fed190608a8057017e281c029854f0656044c08b89530c822ea46368bc314ea025403d8c710d5e1942320c5c10232045405f89bb07e6076c3628505140e0424249869b0c81254e2a0831d0d761ae42fc83250a92250634e867c8d370454192854909b21a7454546418dda20b42f6413d8232045402b80bf13762344503805310ee044c18482ed01e203b417482e513fe299c53a879318da2a1c5d483f308fa001436f8a590eb62dc40a2813d170232d43578f0080af044c08a805715a61a6c5c1864105da0ba44ff87931669190608a8057150a044c5698553065e1a6c5c185f716e2250416384e70b82045c5178641170a124c13e8f9b023227cc029810912a627fc28886ab10e621d4376833307ce07345bc85d91669254e2a9832f0bee04644f9811315a604243c985d5166a2de40e6850f07ce0f5a2a8c5110aa11a6e08b8057145e19045c28f9b022a2a1408c89f302262b4c08483250a92417407ac1db092609f4163869b01ea03cc077831516a61c944a9469b858e139c1f981db092609f41eb853701e203b44fd89fd019a1c1a320cf9b00ae045c5178115150a04644f9811315a6014c2a7832b02120c942a4869b04f209c457d8b570af631b45c189ff07e61a74328857f128218545ba84e7092219027cdc05702262b4c08a83250a921b0482e469b80ae418482f869b022e28bc08a8a85023227cc0898ad300a604241928549065e0c547af8f9b15de21742a68b7520b62bec002869d128215e427387f902c62e0c090859f03522c7a82dc05720c2417c34d905aa0c3044c569811505da0b944ff8c6d16ad417e08a8057150a044c56983250a920b1c82ec69d1281416e08b8a2f022a2a1408c89f302120c54577857f16e92bbe3928b5309222a7a34dc11913e6075c0ed8afb0af62e0a02bc0530232044c08481150dba015c05e82bb13a21a6c2948533090e12442498aeb15ba2bbc4288bc313fe415c82c833303ae076c554857d15d9416608982790afe2aa282bc54f065621d480bc6a90c2a19425e1c54f065618b432848518226045416e82e3158e1bf663689fe8d37044c02b80bd0232274415d86dd00a60cac0848115064a1a6c554800503ae09e442889ff0dfa2bb436283f315060b745638c6d15de2f0c7cb805d00d21c14560854d16ce1c225e1c27903ae00140898115064a0cbc01380cd063e02bc0d4872302421d8c3844a8384f2075c00283150d122d4c54146fd8232044c4e881090aa60cbc2fb85d50f262b9455a83e70dfa0b7c5e1905690a31b7413c8119022602f44e881d7000a0aec0848553065e1afc171868906660c54066887516a6017429583f30d562bb42e085f68d37044c02b80bd0232274436e805302120454192854910a21a6c183827104fa2b1c577857b15da0fcc63689ff1f6618543188aeb0a121aa443986ed0d3a213a7d9c54f1dc131b62a7862f1dc11a6e02b80bd0226014c08a869b05be0b741718ab5158e27fc0a28b71170231b4780c54106560c7435b82630c0219f2636c6af1a052e062a0831d16b52dc619285490d392d6e35d87ef0d711e4e2a9832f0bae17da34dc057017a214408c811313a2014c0848115064a154c2a4832f0f2607340ed8ab515da17dc2be85c10bb2175c56e8ae513fe3c041f8850d0d361aac427886a8f27015c05e88510232044c4e882bb0dba04247cd83150e422d4c54f8add0f2615fc577479380ae02f408986dd02322744084885105763e6c390831516a62a7c56e857d15da0d643c9833310ce0c942a4869d00ae0aec05e8053022604544278af10ff218242cf8ac1063e1e8c0f8829e953f001c1f88a9d815e2a0e066805c90a3044c36286c315da15ec5774057822a0c942a480570d3a2a7a344c00503ae405c05740578226045452682e10dba0af402b8a9d04fa124c3448681022a0cac192860914e62dc433e47ef8bf219f2344c1150226014c2a0831d1a261fbc35b89ff0226045452685110d8204644e0810910a22a6c0ed83f30d120f5a428c113022a293428886c1023227040848553065e17dc2e086ab10e621d419981cd0d1229b437685d907ce2a523f7c6c1022a04644e08053022604242a986150c96211442888690666074c0e681db14c229b454d8f530bae170435389fe8d0f17f4106863916b5015e34086dd00ae19ec0298115023227042588be7000e0014547857f14b5) (ReplayFast.packedGroup 6 0x1524304860716962dfc116843f02420cf47a740dd823227cc195832501ba1d9c16081d703b62bec5c1857b13d618247c28b4a858303743b3811913e6044c56980530a82154c07a8b830b5e2ddc1f6802905821bac02c803700722cd45bc85d907b10b0608c89f300a603743b380f5170616bc5bb8029022e28bc19583250e6a3e1c54f8b4a81eb139c36080d3023227cc08b8a2f02262b4c64280530b26042408a80f507e627ac8308857105a20bc4148b5306662f4c1388afb14ea15fc6368b7513fe124428887fc81bb034c08c89f3022e28bc02985ad0b6a2e0c5bb802909ca0b0439a80dd058e01a45a542c780a60cac1928a9e858304644f983f300a6164c3e883aa81a7321408c89f3022e28bc02983250a920c3416180d305820b1c58f8b4b170e16b45c18b85000a001c57d8b750f461a643008576970b04644f983f300a6164c02e8b53105a17ba519c1db07e628ca576c115023227045428c8500a6074c0ed8a610b5a2a6a418c3f31062215a54dc113022a2a6c05e8aec93eb044c08a8c850a820c7435b89ff0dba014c08c81170be215ec2bc802517ca2e14002800b13e92f96089811514b602f45544bd3800a09e402e80d306652e165f38be50d422f8a4f5cc8513d62e123b3cc85022604543b34b8185c61aa25a4c54f06560c942a4806b00d2089c21c8b4896e33c240a04b67834206325abcf0d0e1a1b3a561c0bd14e527ae089811513d529d66428113022a2d5c56180bf14e92c7640086128b6316c45d64af38cfa19ec2fc8c7a95b7176c5c04ad98ac217c479c8a8b0cd616da558c441012520e64008838953f06841164a8b8be2177a524c5fb08d2108a4a9c1db0bd520ce0ed83f3106525062498cbe8f271a843124709958a1082344c0071639197e26c865f098116562ed90508963001400e8bd2848f09e4344413d837e052202bc0570cbe1964579405795b62b4a029cc850232044c08a805300ae04f406180c11366091c52781db07e612c438485c10b2a27fc17186488b2b015c09e80c3018212c408a8113048e293c0298641022a046408989b307e61b14464887702120c942a486df0d3a294c26c82bd0ab61e9c2ca885d0d191c26258811500ae04f40618119022603044d98247149e0fcc0ed86c5022e280c029854f06560c942a4869d14a6136415e895313fe0b8c38484870922124c5258a4314a219442b986290abd1c260898117022a280c2a781090f4a0f5c434827104fa1aa451f8a510c2a3b82320c1150226045c50184870926292c5e18a508963015c09e80c3022a044c0608541064a152418e84ff0a06292c4ff8941022a015c09e80c10186044c192854909620af434e8a52896304f402b80c30182044c08a850313fe140452385db14760b7c2e08117140613fc5258bc314a209f408c89b3048e293c1f981db02123c1a123c057027a03040618113022a154c19785f7048e140c28089ff0baa291a123c057027a030c06084b1048e044c08a8553065e17dc5b88a5309b21b0408c89b3022e280c029854f0656042437687fb0eca1f0c3208a43000e0dfc19e870914a215ec328802517ce1abc33d4709822604542a785490c0e10fc5244641822604545b88a53023226cc08b8a0306560c942bc857d14a228dc304800503ae1c245b38a3c8963044c08b8115140612442498a430af22942123c13d0226015c06180c1022a154c19785f716e2294c15e86c10b8204644d981171406014c084852b07ce0fc45238a43151617642bc89ff1476294417181cd04fa3cca09ec05700a604640898109022a0c942a98549065e281c09e8a411396091c2588ba904fa190429583f307ce2b5456685f71516176434e85c113fe2ac437482eb039a0b1c799464180ae281c2588ba9092609f41238113022a04f452084db0232272c02981090aa60cbc32089ff0a061bb429b887313f61c9c3c985f70b821aac1848a9f153a2b24002857d154d1e4e02b8a0709622ea424981090226045409e8a4109b6091c32089ff0a061bb44168119139623ac43b8ad50dbe3f047ca464180ae281c2588ba90926091c0898115027a290426d88eb00a621dc08483250aa615241978c330dda219432085f715aa1a7437487f90b2a3baa320c24700ae281c2588ba90926044c08a813d1482136c0848c330a6e1c9c4fd827d0232272c65a8acd0c821e4c5b88ab10dd2073401d8607153e01645678ad9159132d65458640953b1c9c4fd8a9c986704f408980570a022b3454584ff15a215041928549063a19044a0c6bb0d7218cc4a04641827a044c56a805709622ea408a8a4109b604644e580530b822dc47ca86e9104a21743fc86070c1216742cf8acf15722b2c320831e9517154c19785d50bed12c61238113027a015c08a8a8b186612c427f850315a22f0c4ff4247822604f419285490d82091a619c113027a045402b8a07091a121c2488acf15a22b245e189ff15b215e4671811315aa2a2c08c89cb065e0c742bf8aa7000a09e402e870516a6153441681610bda04e42e085c7038a2ac256cc1130232272c08a8a410aa61524014874515952a2e089811913961a6e1f983f115aa15e456444b180ae044c08a813d1482136c08c89cb140e0424376853710ca1d944fd872709622b542bd8579154e2b240eb8279153d12c602b8113022a04f452084db0232)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec640807904ca29da1abc3250a921a62077c54f065603bc1e38115023201544e082c100b62d4c1638a850226293417081171412014c1958109063a1b0c13e847d062a01e403d82b9056e29dc5308a7304ca16cc196c1ff0abd03be08a811900aa2704160805b0e0221a45a98a850226293417081171412321430a832d13d611f403d807d01de29dc54c86a90c7227fa196c2c7022a01545428113149a0b840298109060e0cb418a82b9056e298453985b30336189c2af432d822a01545428c8500a6044c36286bf178a2a6c4ff866b0b4e157a183c117022a0154504827104ee29dc5398c6d03350b1e160811500aa2a146428113149a0b8408c89c10ece0b1c29384e309be0cb454b830706ae27fc33d83ab0a66016c380852910d23fc2299c117022a282408c89c111ba21dc0038a8f0da20d1c66a4529822a01545428767057a1b040898a4d05c2045c504854f065604245a9831504fa0f1e32889ea8757044c08a8055149a04644e085410aa600e454a83d900aa04540898a4d0232270401c8a95006e29b4642835713fe0b1c18382c1150a014c2c985c10bb215447dc8a9a86af04540898055149a04644e08357152a0eac01b8adb14d90eae02a811506ae2a543b382c709be2a5c0898c8509c60cb42938a85057a1b041608a4d05c2045c5048119138204246408a7718da27ac13e86e3062a1bac3a1805b01f6000c003807d151e2a641af880c86af045402a8767058e137c54b8113190a138c1968527150a0af436082c1149a0b8408b8a09023227040848039190229dc63689eb04fa1b8c375805b000e1ee454743078d0a1d9a163c11500aa2a143b382bd0d820b040898a4d05c2045c50481191382321408482c70cb227fc06a8a950072143c640894114ee31b44f540d58ca6150418e8113022a32143b38055150a19644ff86b70d72170402980d506ae189c79c42c7822a015454282bd0d82044c52682e1022e282464280530b26153c19581090d1a216c4338869066609c413e8a7713d631b44ff8511202d0b0608a8055150a044c52682e1022e282408c89c1190a014c2c981090a6a14c41f683f307ce0cb454d8a950b5e16ac3b38a6301aa1a34433833304f209f452d82998af627aa06acc850a82044c08a831d0ca61964069c9ff0baa1ae202acc8500a6164c43b81190226034c36e80bd13a223d416082c701aa0c1c14c82df10a227ac24983ab0ece213c3fc886110c6219c39086eb078e02bc54e80ad019a0f9c36b8054878f321406980bd022604644e886dd05820b1c06a830700a6164c14c83ab109e1d9c3fc886515de2b744318829000a2aa42be885715350eae64280d3017a0b0416380d50226045417189ff05be2ad408c89d10576014c2c9852915360fcc299831f0b6a16cc570802909ca0f1c41687d307550f1e08c811313a20fcc2a0831d12a617041e3453387e6009c0cc8f51104a17ba294c541063a169c2eb83c78d723cfc35d42c78232044c64280d3017a274402986c50d822a6c57885ab15c200a45e042c18232044c64280d3017a27440298541022a0c740e981cd03b60c7c55a8a9b0b5a0b042eb8b5a858304640898c8501a602f44e881db1536014c08a81d3063e16bc57080290b5a1d9c33d8057181503560898c8501a602f415d86dd02120454192854901aa14a4243849309222bac4f58add178641644ff833320ae194c34c905481ab044c64280d3017a1b740298593022a0354138827d04ee2b1c4f58ac118da27fc0cd8767109e19ec82a87f910ca216c43482c10a122bac3188fb2858304640898c8501a602f44e881090dda0fcc3548a9b0c2a27d20cdc54f064a15245c4903b0d31035608c8113190a034c05e89d105761b740298593021204543718f5f062a20a4577819b1506035416083d7109e139419685ab14662a6a160cc8501a602f40898aa915ba014c2c982c10bd615f454d42c18226321406980bd0a82154c2e083c707b22b9206ac10901a60aec7af819b0666219c37188290dd604640898c85017a274402985930a82045418e80d500b2149c0138029063e0cb42da85af0ece2a6c34689530ca6015c2e086b8833704640898c8501a602f44e882bb00a6164c08a83ed07e60cb454d85af063e009c5b740d58dc60f5c37580d500b103d635c86bb01bb17e479c40d3822e28bc029854f01a609c413e8a75173a27aa069c053064a152407a8b870d32045c517854f01a601ac5bf843f0872159c59940d3823227cc06e8b1f03a6034c08b8a2f190a04240cd85330a5e124c55289eb0e6e418418a419b864a152407a8b870d3204644f980dd163e009c0e98117145e32142a78113022a207c5ba819b0a6213942708f97065a2dfc002834715f610d42ff8576833704644f98117145e037458f881f16ea009c0e980d302262b4c6428109154a3c7c3998737000a1c8457d80ab0afe03b44f586c3062903d607a89eb0c0e2dfc3048b4b022e28bc13e82c1023227cc06e8b1f004e074c0698c8500a6164c2a7832b064a1524116843f02420d1c0cd8b7515de1dba07ac11913e6037458f81d301ea2e0c36080d3022e28bc642810920c215ec2bc8afb16ea09e45778314858304644f980dd163e074c07a8b83004e045c5178b77058227ac2bd8579178e2bea160c11913e60fb406e8b1f004e074c2a7832b064a) (ReplayFast.packedGroup 6 0x29f42d586e90b5e298c00281d70b26015c34680ed10c21c8405640d5822a136426b86e90b5629f2054c00503ae03cc29b89fb00b5015e08c81151376164c084853107da29f42d785ab14c61ba419988670d190156642804f00a6046408981151396290402a89ff01ea03bc1f683f315962b542d785ab063e19ec0138c0a80ab044c02a8aa70232272c01a804f190a014c2a0831d00ae0fb41f98a6515962b5435d86b90b561fba02bca07022604644e5800503ae045452084db04fa124c361859302120c942a48a9d10ce14dc25b87f90dd21a643358f3880ab044c08c89cb190a014c08a805519c6074c18f85af15960fb402b80f480ab013c08981151482136c08c89cb006a3214503827d09261b0c0298593021201544ff850301aa02a456440f5990a013c089811513fe03bc2818a4109b600d450384930d86014c2c9854f0a820cac08483250a920c7408b86ed10ca1fe43748699207619fc30085ff16921c1c03c826508ee3fe2077c3250a92194c34c90528153044c08c89cb021215f405440d5800e0fc454e853680ab013c08981151482136c08c89cb006a321450384930d86014c2c9810900aa015c054c83115a9015e2a0831d0be203d202acc85009e00d4029811309fe2b4429585930a820c7402a85ef15aa17c435d86331e7101560898501159a12dc08a8a4109b6281c13e84930b2615041928549063a2094413885d10921fe432586e90c2a1a642d88c7b15b21aea01ac04f190a014c2c981190226042408a8117006a02fc26d80c11396284456b80550afe15ec564869b15aa338c24886c510ae20b457786ed04e2140c37e8a7480ab013c6428035017e044c0608aa7190a013c01a80c1022e044c05f8a110232272c00281d715ae014c2c9854f06560454328869b00aa01740138029063e2b2c2da901f0dd2189c31586290bf2015c7fc809518e1015608981191396153c34d8117142200140eb85490e0a2d4c39087c3105a20542f78acf15aa15e4564849116c900d60278c8500a6164c08c811501de035402a8035140e26ec054816307e60fc4543857914f5058e08c81151376296400281d70336016a054c119022a26ec52c800503ae09e40898a410656164c084832501d600e40788a7f05822a1c3628857146620b44178725145a02a40b18121042e08b453742c18a8204642a981170af217c401283db17a20a6623883668337046408a89bb14b200140eb8113148214142a781090a92045c3828b5313f61f0c41685ef150e15e40128a7b177e12441bf8537067a135421f8a80806b0cac02780d50c2a32140298119022604541928117018626cc501819b146e09e40eb8005006a293c2bc85f1004a290c5f1849107e20a643b2816302c20484160805b0e0a1c84057821b045a28f2160c13902260454197831d035e071451d4299822a046408989b307e2045c50184910a82154c5a9879d00b60df41a983c507b6291a01ac113022e0454642804f0186280c08c89b3000a075c13c88c900a6164c43b81090d8a0fcc42b8823105a20bc4348b53145a01740b18b6d1dea1c4437c80350c8227fc091c663170100d639282790dda02bc26b84d51e1a048c01a4055990a013c07780530b2601542bf829910ee04640898109022a281c4dd88d114822a1c53d85050d8a0fcc42b8491000e20b43ce86ed06fe135c26a87468533013c64280530b2621dc08c81130212045408b80c3136623245018a4f14861b141f988570922001c41688290f3a0dfc00087b503361ff426b8ef08337013c6428113022a140c27f89ff1786292a077c113022a2ea40618a5081ab153c195865080ab045402a857b151101560278c8502260454061857b14a1013e6428119022a015454289c101de075c0ed8a5b15360a64029805501de321408a8a85023227040ed8a9b009e2bb43b381d314c216a40eb8a5b039a29b41878113149a045c504831d09260354056807900f629dc3d58609065a29ca06ac05501de2bb43b38115023227040e98a6100a6321454281db153616bc54884e307da0c341898113149a164c084871f0e4221743fd868d0a1e035454a40f381d603cc028cf750159013e08a8119138201440278be881df044c08a8055149a045c504811913822a14642832b064a0b1c07780eb006e00e45368a950b2a0c1c18582b9056e2984539819b13d6124c16080ad000a3e1452d42c180a6045402a82c7150a0c1c64282b914c216b454d82c10b261c8c41485ee860f044c08a8c8500aa0b1c0778a4d0232270401b8a6d00722a542ca89ff0d7e0c5407980eb150a0b8408b8a090a9e0cac08483ab078e27ac183835910d2405a1e3c49304fa3e721d5c315022a01540898a4d02322704077803714da321407982c7150a0b8408b8a09021200140038a5b151e15fc4f586c304fa0d64434835707560f1c4ff43ab822a0cbc18e86a90d5618642e08a77028a071218ac2c7064a152418a40ef858e0c942a480ef062b194c34c40ef822a01545428117141204644e088dd10ee03bc0028a5b0dbe1d3c18a82b9056e29840928a730256305a18ac117022a015450482c702322704077800514b6001c547857f13d609f43618a85022629341708109062a1d0c1ab83ab078f19ac2bb43ab822a01545428113149a0b8408b8a09190a0cac084831d13fe40ec33f85110c02)) (q (ReplayFast.packedGroup 6 0xac4105470b877e401a384c4e906691c1e1c78366887b3d1c04240e78426039a21dc43d0a8610ea382c2130dd309843748599868a1ed43d887511022166409446e98b36165c09486e90c25098608d83371e06204c13088110ea2184c2d181288e03406c6bb46fd8a66204a37cc59b0b2e04a47b286e990221d3236ecda30b1a3672368c441045e191431f46cd8bb6190a34dc29b09723b7a346c6cd0c211a1614d84b91f7d19ee3f38fe28ceb043c4a0453f8d7e14fa338c11f1ffd195619d88548c830cdc368463b8d8a20c2123c111048d18ce08f87e28c63046c77e45eb82221c2a2eac4a115f1172e2728f348b87140c41545b58ad20c522d8c10f0ca916b61f190428b53047c000459582d2238a2a8c11b0dbd14d63618706858f0fd41634057839e015a299c339208114ae1f08b2e8a530ce4635404f8926013a273c6030845138e1418b6889bf159446a44d98bf23c4a26ac5f90c7513460df85e4899f139c3fc405585ea0152180c301206112ee19c8ff2896f12645c9447d85222cda1edc2f5132d0f1e301820c875715ac1a643578c06082a199c4fb15750cb62138f3d0896203a18ac1a1026d0c3e0a5814d02ce05947bd430d87f6018a185c5f10b050c268068208860f0834182c2c904590b1e2a2854b07ee10e41a542c1878a06bc4a3421789a214e4267419b88a20d6a0b1cbdb0ead03d612f814c81e717f412d820881df123c32540ed89da1a6206ac2cd0ce21a62069c10f04ee3d7a054c1cf0bd9015e2e485ec80ab19d428b86b880a73ce434e404f84fa192a01ac5410226045418e80530b26321402780550182030c02b89ff015200d4293852b0a02291c0698a53057a1a34431882916b6045408c8113136617042ea8953149d034e0898115190a015c4ff804f00aa030c0608053023226cc1ab866b0b62157c52285b3063e00ac60040a9864a15243298699142d00d60898115190a015c4ff8035009e015406081170186280c249811913661b0c02985930a82042418e80d3060a0b7c51d80f30152294c34688650dda0fcc1f38a4f148e175c57986b88153014c01a86c3190a013c02a80c10186044c08b81151406124c069830500ae27fc07980ef0ee20c2408c89b30b261504084831d01521ff441480d5148a03d4076831e81eb00ac0cc40d58b26044c08a85ab01aa293a079c113022a0c942a484d909ae294c52285b10d31035608a81190226215c4d940d382260454642805713fe00d402780550182045c0618a03092604644d986c300a6164c2a0831d01a620bc06a831f0572074c077853109b2135c5298a450b56293c2f585c10b621ae2077c8670b26044c08481150a6e1a340548a5281ab045408c81131366042406a853707da0fcc52285af149d0356089811501dd034e01a8c85009e01540608113022e04540618a0304fa04644d986c300a6042406a831f01a603be26c84d714a616d452240d3990a0454089804f00aa030c08480350d86030408c89b3022e280c13e80d5063e015c4ff849300a6164c2a0831d01a6294c076c5ad0b66293c41985c1175a1ae206ac2b903a60cca069c035190a013c02a80c10226045c08a80c3140609f4249811913661b0c029859302120af4346833310ca076c0e986ed149e0c7c1f685af1489015e01a8c85009e01540608113022e04540618a0304fa124c08c89b30d86014c2c981090cc6140c171805714a6136415e868d10ca219c376833307da0fcc0e98a45149e16bc18f405780aa0b8c0278035190a03040898117022a030c501827d023226cc36180530b26042402b84d7148a16ac2da8a4f063e0ae4519405780a6321402780550182030c05482e30a06198c01a8113022e045450184930d86042402b8a430f4a21a43f886ab0d52185430b8a4b01a6102425d40d38226045446488770a9e1504239835f148e172c77540a9822a046408989b307da0fcc52285ab149d015e02a82e3009e140c331869f006a32140608113022e04540618a0304fa124c08c89b30d86153c2a0832b02120c9418e800707e21e9429b88690e4e1aa405686150c32185c03c8a3f149611dc13286030cfe1c2202ac119022a013c6428055017e26ec50383250a9202a426c84d709aa12bc3748a810d32015c00280d514b1015e0298c85009e015405f8115023226ec02b8a8707e6076c4688035140e09f4249859310ee044c06980eb006e00e40568a6714fe1c8c2ca882913fe17ac2e18eea81ab045453e88d1023226ec43b800714f61b442bb83470bfe3342069c119022a26ec1f981db00b62d4c41688568153046408a804f190a015405f89bb00ae2a1c2828035140e124c36180530b2604244184057823204540278c8500aa02fc4dd8505006a281c13e84930d86014c2a0811302120c7406a805714b2034c29b86ed13f621940778a5f03a602a453e85ab01da1ba453186530cae0f5c4ff82e90d72175c53340ef822a0cac19285ad0dd218247c28a6e8153046408a89bb03a600ac02e8007015103b606a8593022a16bc2d58a630d1a1ba2069c04f190a015405f811500ae296408c89bb07e202a62be8a7a80af014c642804f017e035408c81151376141401a8a0704fa124c36185410226042418e80a907da0f9c53e8a7f0b561ba402b86530cae034a02bc0bf022a04644dd8109140e141406a80a907da) (ReplayFast.packedGroup 6 0x4dc0fb81329dc706ac5b34edf837208aa57dc11f15f538660bf838f0b0d1f862018f528db71b6c3f04d898852371236dc4270db535d642b8561200e1c1c1c781750a36161c24c84769703047c5c047e1969e1f82689c17502951f863f0833701863aa2687c5650abd2bb608f8aec8fc32d3c3f04b6982fe04d2412c427042620945654b4f866e2be62138b688fc31f842b28af904c239523f0cf3f0fc11b4621382130c22103c3688ec89463162c7524a2b9d922d3c3c1818f0f6628c23f0c7e11456343c3c18d131d0206fc6348f37045e30f47314d1384722ebc6f34d0f823e402a3f0ca2b0fc2109c14d8fe30fce1e1453f8bfe8fc3109c14d8fe30fc21f9c3c28bff047236325e0c4271fc528ae5158ec11456109c6cf87e1853612e43f04a2b884e28ac5e08eaa9457047c5154d078be21602678c09d0129338e6718de28dcb1ef43e08ef70dca343a5a4c44b16912f4676e8ed117ea2f4409f4c07884e301a671c58b1bc11d2e107874a969327d420787df0fce3b443c28b491eb533561b58cbf8c8a161a5a4c20f03e62d224fac44b13ea328a65ec4950c7d32d60a785849903161c0f685f698f7112c2074c71819a3702636c20f00ed31ae19b80008ccf16343334c5d847a113c5bf4c3389723aaa605c5f10bb92fbe731858f1cbd2f9e08e811b1c312f960f5806497c714743594bd38be216125e8c14f1f4d07de107814f03ed28c651885be8187113c11e811f16da18cc38d8ef7010e030c7b847938b1e1e4a3d7c7af178f3b447774bc584763bba5e1cee31ddd2f0619b8b68977f027c0424bbb899200d238cc7191d912ed675e858f1d711e0608f878097532e746f34ba38b1e38e25cec58f1bc528262138a0897271fa422c4315844e0c525c5c2150d092e1e70b858f1c252e1628e86b89707162c760485b90b6299a5bfc0eb16fe2db23ccc79905452e0625c829b159b03ac5668b6c96ff1c6c04347939e0620fc3c94b5b97de2d6a5bbc09f041e01d25bac5f90bfa3a4a5b7c42915952da62d48aca96cb0e242fb4b5b99e23edc0b48fe7029604d40ee82f716af40341154b4b842a341a5a4c6c902812d168068066966f0bd435d4b35823a3baa597c55f0bfe38e257dc2391dd92be62b08ea495e70bfc2ed8cbc95e3148c1ec4aef85262ffa576c23917692b9616482268f0308e43c04ae186d63fd256ec2150ce12b6e10a8fde947b027c51e4ad7885e3c3256ac09f00e92b4e1e883688ba31a7c2e843278b1e0c9a568c24b04552a1e19b8a8690af215c3834acf866e1d1a566c72d01951f8607587e108212b2e3f387b514112b263d98f251411195622786548fb308e477743c98fb20f22563c23d0f2500ce0c98032958715847464ac18856104255fc2f302052aee55d856b0ace397255dce9b0ad23942520c11f14812ae634086128f9f0dfc3e187ce956f162c73e4ab5809e3e340564aa98102032a553c849009d2a962b085651cb92a7e2b08e10953b15847194a2d874628b47864a9b8b1a379a54cc21503f12a5e066842f11b12a561df8f1895231abc33f4a8f884e3e2a544c11b04362d5a543c3a30e8d2a160c9881c8db7047c19c86da8db3047c25c829b0b1a1b643334a83803a28d40114a818746190253fc22f18d129f60a7813c80831bec0204a7b8f0607e253bc451047a30d23a4c74914cd19a619c866894eb1d6c7654a738b163baa537c11b14b30ce452c4a6d885e086c3744a678422049a532c23914c7054c530c749024d297e2c68bba87bb12ac1ee861294b70ce436f4a5994a2204a529c14d05020522528c3390001293e04e807484c3109c1098260949b08f47744a4b84be052a522c21b085628f2521c21500e9290600090370fce104251fcb7d1fc928f603a902d1fc928ee1b78a14946f0dbc508c427142128ce24d80b4945f0dbc5fa487b813e10ac10d8f8b10f601d2516cf81068928ae25c858f1e452896226835c942f0dac1a546db8db63e2a508c3431f2611341ad40b3816602dc2528020941f14547d74857a00e05d40a4814b096e215a504cf1b0685281e2358366900f125421f46f5824e004c37a874e8e97053c093453f821614fa333c6830ccd169609485a5100e1d2a417c22b05ee0f1a37cc229045a0ac413f83c68b331574417426184c21be42cc49f59e2e103a4f9c36f0d9527ae18d832902de3f5a4e8c2ef0455272e1c5801e932f0bbc4cb49478aba251a4ddc9bb139628f40608ac09397030c56149bb94de2d2c05f8ab8932f0bc40a649538ea206ac5c58126928f116c7ec841e928311446c4425184a231740a548e38a7214ec21f48dd8a8a152c21f48d58f6a0d0a433cb45156e01f4512486390c62afc03d8a2a90cb0a0c05b4863810201fc5074861883e218421145f3879e17cc2f0485786be215c1af858907f217642fb486189d210fa1c6c45b071a0d9a42ec12710b73ff43a6485783c6162242ac4ed0d2921464088610904b1d443c28824909f084c10d8d749067084c41248319746184a417c6af0c7920ae3a78783104b049c0a78f911d911d5616e8754903f0964104480f837e03d2406c25704111fe619b811b1dd51fbe14983568fc70dbc1a147d38e9e3f9222fc38d08be0d9a3d5c74f024d1e8e0a981408ee3084c7ad456f871a15bc19a85170bb91d9e15883568e470d0c7c9835a8e3f))) (q (q (ReplayFast.packedGroup 6 0x26444b682e70c3a079c356879110e9044602b81111b9a2602088c11b023a044446d8be71aaa06c60668db682bb02cc02b8047038a015c48980ff1f5a096c79a411180ae244c08d811d05a241242fe8fad110e391c29d8f33132103c60598057008e07144898877023604745f380eb01e237c4088824d04560a944a880bd11b60b4416a82d9185e082c4c78e490aba19644c886830bae16e4721411192262f9c08d811d191e3234059808900ae011c43b894502220a9415881850456244413681970f120d6416282c3131e236c27d86988223251408d811d191e32344898877023e25441028f41017a392446d829705a208ac1368caf048502ce02b89130236047418b82ab05fa0bdc0de82ff12a223cc5f38991017a236c7a08f7d12523922044c0891136074c488818700ad022602b81c7131607540c3891080af248c02b81cf039a262c0e3889a80af248c0598047122621dc08d811d00ae226c04488f3006e06c43bb854d0f1a044415282ab045609b40cb894505020a0c48288bb000a05720cbc26d1226047c08e8243048a020403d8615130222ec148898d0c32264428e8f1e8223248c08e80b300ae226c04488f3006e06c43ba879503f604440238877023e254402c88db03663df44c786c1057a0d641368197045506ce16a818c832f047c49180b3011223cc08e8057113600dc0d887750f2a254402c88db0eee1e340fd8111062e065c4a2824912a23df44c786c1057a0d641398271131a11f445d419792a2248c05980571136022447980371226011c07d811b023a0bec12989911afe35f46c98b67017a065c4944089924602cc02b889b0222011c0ee811d110e264404481b30b82171c2e6898b12da0fe45784089910e264435f8951122621dc08f87770eea07ec3c6879503ce0aec17c80ff020a08ac044825b0a760ad445d8359053e09f413b8929131a2e2449942bb8eee1e340f3877910e2221c4c88945049204046298523130225b430e85cd0d5909264a2811f023a01e4121824904e609c430a898d1176129c32841e79226047c08e831904da03fc03c824d0f8d07760598047122621dc08f811d054a0aac797822b020a01e4136824d0a4625144b6824300761e3c3bc81b081670bac1748991110e23ca02bc0b31246047402b81b2838f011c79140b3808e02cc49140fb922621dc30082b10cfe063433e820b041a0b5c13f82fb0455015e491804703f6208c186806312da101c02b898a816702cc791898a80b302f415d829c808f04740e3832303ba248c023889b03de079c07d831b11e6221c4c882eb00b10c6e491811d05d2016602c81b2832f0ccc46d40fb808e226c0f7898b03ba248c059c5c10b8e17244c8896d07f614841ec40599316244408d87751ea2016446d82c3032a065c01685930b3e25743d4898e80b3244408d80e309f213ec4c7890d058a065a023c1dd12460c8c0e3811d008e24140f281ed1222262c02c88f3006e0ba40d8877b16a627f4013802b11b6200c4ae4047863603ec07f814f03ba248c08d811d11e600dc02381491afd011e0ee8923023a071c479803705d206c40fd814f02220c8c0ce891100da306c023894504de3dec1ac404792220774491811d038e23cc01b82e9036207ec07d814f0222011c4898c1b016607f449982bf0a1709d41ac40b39222077449188f305d2254415c80b281f7053c0ee89230646071c489811b023a0f342858d7f033a244402c88f3183603ea285c1dd124600dc02c88f2879b095c0a340fb9ef603ea02cc1dd12460c6c4898fed110e04144c884fd0a46147c1e6896d1302016446d40fb80f2044408e803705d206c43af877b03f622ec3a1835901f609bc2858945011a26020eec31b122606e40f181e103be07744c589110d8a1dbc08288f30ed2264435d86b90bfa0ac44a882e10572083412d80b28ed30c6c3b781b903ba078444d81df120a078c4c586c5020a23cc48881b71226046c08e82ed0316254415c80b300f21da40798c2f025e3e067238e490d4239123b4c323038e1da42f5c0df11b502ce44d89050bd622ec19480b28ed3144417681111226046c01381950ed23d4439d8f5f01ee09bc05e894503fa25427bdc2c505863dd64c78f4f9efa236a3afc9130236047c08e800504f217ac0ae82bf05721d7c49989510f1207f43e3c24312891dbe0f0889b03c6262c1f981df03ba14ec29c8911120a0ca419181c70236038c46d8027058606543b78b5300ba000c00280bb11750f3629c832301c501661f381c70236047401d82eb0b9a06cc3bd877916a61f1c4388059079a1ab4013844b122206746c24f358a7604742928bcb0a3e26444c08e7f1e67185430b861d131a3b844a24ad192260aac1528877188a2b446344f23880e018a78fc2ab05621ada036c1b70291004e378815300da004a78dcec90efe3b740cd4f1985ee078c1154f1781760242683c5611a0d3c4e2b085f11e1316ec2db82d715893c062b18f3e9dfb0a2404b4ef189d2125428983348feb0d3c1a887f508413bbe28d83d899a70d3c1a6849519a53bb625c8acc978704745e14033823600ca36cc33b0db119a608e86688c670cec319463b822218ea6d5c3391b5536ce2ae8db28bd7075c2f545958652165276bced70ed5217e08e885e903f17ec40f405787ca015a185c56106153ba641a903c83ef) (ReplayFast.packedGroup 6 0x38a40668dca849f04746ae42458362011c48980670562047c0ee82a501da3b3c08e82451f5e284a122c91300ce0a9402380e5023a06c4158811f03ba03b47678e271f5e0912124c057042d091654b8dc8843b062409741e7823a364c6c7889f1a7d077627584cc836306c406941cf88da073a0d8c11f1226019c15581050362244c033804700aa0f6c0eac1bf04b205320d8c0670316019c0d88ad10bbd06c608f891300ce0ac415582a5008e21dc0a6824b099a052411581a703da07ac0ee41658a8613320aec5af1ea5047e489806705620aac152804710ee046c29c85150a2e146428981b102ca075402b811f1f9a13445de8185049608ac0db815d03ce2494609887f1b0225046bc41e79bf2399c2288e56823f019c02385150a2e146428981b102ca14f448982b105560a94149887717ce079c10e822b0372047a10ec067008e145428b85190a2606c40b2891317ce075402b822f0526046c08e824d049e0a146f88e471afe1ca407588ff0c2e23e20f3c11b023a079c6bf8bf910fd075648981b1008e144c03381fd0a2a145c28c8165023604740ea8287043a051c720421d8316019a0eac067008e145428b85190a2606c40b2891305620aac152829310ee08ac0ea821d037206dc08f8be6843b046c08e814703ce07bc43f8d7e83cf046c08e85e3124a39120eac51903be07ac0f681d482cb244c301853b05560a9443b811d02ca087c1158861033a01b4059c56b0266077c0f581ed10fe178c05941659226180c29d82ab054a21dc08e80570312079c140822b03be07ac0f6887f0bc624940b28d9083cf04c42b588608363011c48980670562085a0c2c5fd04b2190a0aec11b11e225ac4c389210b9a00f46c3411f823604746bf8e45122606ac0e281e303c205746f8811f030a25d40d881cf84b6026a0c2c11b023a39141e280391c7e228c52b81b0823f23fc08f88ec82bb03ac66188ff023f171447b4111878e41341ab40d3823604747204067808e034c088811b023a390448980d3037a06dc43b80670456092c806820480cf011c489815d0642034c0df81bd008e244c43b825704b2051457e821d00ce244c16982d1056a011c06981850222046c8098245049235cc08f81e711bd047e08d811f039e2384484891912ae02f40e882e1053a1a0c3cb41cf8236196446781cf019a353c06680eb1a7909265f988e8848b046c731421d92260874121c601209108764898357042e011a0f3c9a112aa02f40e7ce210d42387a088c91310ee04440de81b7032a073c11541959226087c12581948223044448981c71226088407681e702b907ee0fd8e6d0856370a0fdc42f084e371a0f3c913043e088443b82f71e3208ac03381df023a04cc2b4856b076e079a088c91310ee04743008c2f1762083410f82f71e3208ac03381df026615a42b58111076e19b40f3c90d1cf506c608d811d1f01061606980470a323eb2069c04701a6244c43b81b1031a06142aa811b023a052472041dd9226046c08e887f1b0e35fc49282590d75075608d85150a2e178c43f89251b0d06c6489815d05f20c5c069891302360474072815d04a609546bf8be71aaa37c407581b1118d074e0ce818c830b0d5c617821682bb0f1c1068601042d044630080f19eda30ba069c9130aca157c7988603042d02ce4928d90811339c43418e6e80db05940364059856e142a02bc6030411011e48980b301a6057406989450166022402b8047122621dc08f811d01e2254416e8111043e08ac17e82ff11e6264408586bf030a22ec138807b00b2090a0c2c6bf021625144a882dd1226047c08e8185131a09cc30c824500b31e2c3c4879506b2016415e8f74830b129c82786508223034c0ca80f18166015c023891310ee0aac0c2822b043e04bc0b3828d1176011c43b8913055608ac0598057030a087c097817b1266244408e805f1136037c46d802700d2351a069c0b300ae011c489887705ee073c115821f0502034c4a88185025d034e023805705ee21dc48980b3039e08ac142898d0d86093407888f3043e0a0c45d89330112047c15b82e101a604443ca829c839f08840e3c18b030e065e5d5820a832b0814489415f9226057615282210409044602b82f70166011c48988770456087c1428933131a18244c78111056216d434b411191e6254405e8f4e81e30bdc07f40b38166046c6c140b38166015c023891310ee046c07881bf0222092c12c822b054a25440ae81ff05a619f435a89911252398a0aec913008e02cc43b80f10222092c1158057028a241412c8257037e0224499827501fe244c1528951056a046c08f88f302160b840ae8f5f0f2a016414f88db0ca60b6435a89291321057663b80eb18bd044607880b30112015c023891310ee046c08f8945022223cc08582e502ba0a940c2822b122209b40cb878f0f161e243b1876d0f0e057c49982bf06b2065410e8c77019a17aa0afc26d02360474143815f12090576078811111e6015c0df80b3008e254448988770236083410285fd0c021ad44c8900d04560b4416988db125202f471141118166011c4898877023604444a8820d040a17f430083011322403411582d105a6236c4948d5b18e2388a088c9130166011c43b82a51e5e05cc11540f18166015c0238877038a170407888f302ba2514088822b1b9a3eb444389810a46)) (q (ReplayFast.packedGroup 6 0x190243ac35b06d6137a433c23904823302431c25b0121214e66c83c519e920be089811514d600dc523481397ea00043e0480986723362403c59f0e9d200e2a0854903122eea3e3c2030abd1d1e19b842f0e8d1ea62c78774808f011c7dd41b1808e06c23cbc04715011e560238c6a8f27011c3c946fd808e1bf2363c0470d8d195602386548f23011c5bf478f808e29ca3c6c047150d1e2e0238a588f13011c7734787808e29423a3c0470e8d1dee0238a5a8eef011c4294775808e3baa3b7c04717d90c9e02383268edb011c5e746d3808e1b4a367c0470d9d1da60238ef48ebf011c5b646df808e204a36bc0471e051ad602388088ab7011c2ad4687808e31f2000c0470001192602386d68c83011c5cf4639878a0d72317c047201518260238acc8b970dbc2e545eb808e30646308c79194a32c462e8cb28bc7011c77645cb808e19022cfc0470dbd15360238ace8a1712ac149803489f7011c3da87b10f661e14408855b03f2197430944f98aca2da227ac5fd0411133e2b28e188877128405a431b89e210e20b3c16702950c3e2b1858685d70dac2c342e9853e02da173d00f00490b962518ee085b7145c27342d58a260222168c6970d3a130c279808883bf052c0ef814c858b06ec0a481ed0bc10b0e2ef83d10d6d0af635d8afd0a3a139a15dc28900ad0a7e24d84a1083d0a7624d809a852f15945ae4271892a13cc19a425d85f2025c080424f8a1a1afc0ed85c51e9509261fa83b5076e13dc2dc42459c5e30cc751421d89ae1e9c3f984c083cf171432441e58ad204ca0f1c56b026507760ce81c782ee04ca06fc2d501bd070e16880e283730a0c7c441b384fe27420d8c33b0dbd066621588a71e19065e2158fe5103a3c3403b861303a20b140cc8f4d099d06562158b8a823b070c12e411b90c6219a07fc4e90a2e0cd207dd0350821034e0e08ede816738b4033ce9909723a82023c0470166034a023c067008e12ac48982b10c0219fc07f80fb0cfa21dc617820d05f608ac0ce818d0372077c099856911263b9434381a700ce244c15880ff016603ec3008047095619f433f8877023a221c06f820d05f608ac0ce818d03c206e40ef81330ad215ac44987a903f610ec31c862f121e225c4bd897911de23644ad896907ce1b0c24284ff017e172a07fc0b300ce244c15880d3043e30ba059c0fb1226019c30082b110ee02cc0de81b70456092c10640fb9226019c300804709560ac433e82d3209102ce48980470956019c15880fb031a07940a44067816603fc0a6891301fe046c023806702620f1c15582a500ae02cc43b81b716ad03fe08d806701fe386a0afcc450bbd03fe489811b008e019c09886030956108c5ac80b304ae022407f815f1bea360c07588ff0cc6195c47488fb054a2b120afc11b00ce398a098ce1b1cc612e472d40ff8166244c098825304ae03fa098c0b30262147c29d815f037a03fc04b814b051a344c05d415f829a02ca098c1051f5a0974080412b97aa148c7d6814c823f2e542268e588167034c033c0b3023e244c10f8047023a019c5e6828100ae0392033c0b3023e019c48980470956047407286030846201c044411f9226087c0ca81670439019e08f812b122602cc10f80470956047409886030846022402b8aaf096e10cc03381479cf639ac1d18d5c8263011c08e80e4823f04ac48980b3043e011c255811d034215a4767813109e2059c08f412b922602cc10f83210d2e1a640d08569028e059c09840b3922621dc059812b054a0aac115806d0d32051e02384ab12260474279811e8257244c095819f0442065a095c9130166011c255811d0d2e1a640d084f30362047e04480e48167047c059812b1226051c03682531ec2067c0d9414790ee057c187412b808e047407280b3023e14f402384ab1226180c21183c70a36147409582f716ce06340a385e51ea5051e08e89250bc639f2059c11f008e244c43b811d054a0aac115806d01ca244c02384ab01120aac43b82a5045601b40ce853b0a7204740a382010846146c28e851f016610fa0a3c913055621dc152822b00da011c08e81470c0603920a3c913055621dc152822b00da011c255811d04120394095c42308ce1194134411f90ee047c0ce819f0456061c48982ab008e04740e3812d0256051c68680e4828f094c0a341c786ae081412980e4823f244c08f82a50367088416d81c70365047e023891310ee04740d8811f0ad23dfc0ee81e31e3208ac15583c701c907764898877031a0aac11581ed026506c6489887700da08ac15581bd0319047e02384ab122621dc08e80e50c06108c04481b1092a0cd408f83f50802038c1db856b02663fb40f3887f0316077c417411f8362038c08e811f1d0106c648980470956047407280890c062abc27a8433023e357c7428e291b9639c41d180cd11a5047e08e8e7b1aba1a0c13840e59cf23a0425c8e248113180c2104047808e0222033c963125a18244b040478362244c03382b105560a94023887700da08ac10f824b04910226489806705620a9402380ed01ca047c0ee824f048a022413886831226019c158811d1d0109c646f8963005a2452044c24f048a06c4023891300ce0ac408f81dd054a03b476780e5055621dc0ce822b043e3ebc10b876b00ae0224142893b12fa182c4cd4089823a1a0c04483a311a6) (q (ReplayFast.packedGroup 6 0x3460898117096202444f883310a820cac2a4832f0306159479884cb0f8e00d2051c0a513e2033c08981170962024411780030662150419581190a920cbc05180d1138a060c2b28f31099600d40fe89c900d23142068c4b10a8204642a480bf017a05043ad859f111e324444e40a38232045c43c80a30019033e01384b10a82046408981150a92045c004800b134a269c05f80bd135e32444d540a5804e12c42a08119022604542a48117014a00240ab800b02aa26944d380bf017a26bc4d582b10996073c78f89b10a220bb447686bf004e04241b7837306e2033c47d8c4a819f034406783d6814b009c2a081130aa6045c15f8007014a23b429f80cd11e22fa40d583d5102d029601382bf000e12c419783310656000c052818306d60e741b784de8a7f2fac0248c0e89bf045c08a8113140622a447886cf006e1c346078c2300e61094373439d857e2ff40248c24857f12c419783310656000c052818302320454013836b073a21f415f8c4d17fa167c36788f70eb61bdc38684df00620e7c0a083ab045e331402b833f18d90e7647682bf8672216c089811711360502052c0a5004e12c42a08119022604542a482bf110626d44e280bd017e167c4e989d70eb60ac42658603073a325c1b78c6319290e762a085490962046408989c5022a26d405e89d3056202fc4eb84cb022e26a4013836b11da0dbc0a0822f012a10544ea86e700d6312a15fc0270226045408b8007140a282c47688f1006e2fa40668c0e814b009c0a9832f09620cc419580030242060c2a08119022604542a482bf000e26d44e280bd017e274c05289d6857f12c42a08113022a152408b8a05141602f405f8a1b143a029615884cc81471bc4367402789620cc40898117073a27c40498441004e30c460a8c1910be1f9c0169009095630ec1588034804f044c08b84b1073a024c22089f10662009c63c8c8b1882217c3f38ce6804f12c408b8113073a024c22089f1004e315401684ab097200d41588c58804f0e7460080270226045c2588091012620bc4f88541023204542a48049019a21f44d989a5137a1b3c05180a506be1bc437b89bf002200bc01883e103a2132401a89c11e3e07f426b89c30ee60afc29f439d91c22ff462688f709be12c44708c7f019a180c61280270006153c08c81150aa601241ce89bc804f238425883310232044c08b802719522f64048822f003a20240a78046900712e4016463791562fda013c1170226024c4f885410232154c2a484c9100600d40c58bdd08ae18dc1af83b51856009c60048fb896223e63018c62873b318c1ce48f7905e12c2479c153024d23c619c885b027d12c62588cba91df31fc476cc4d019a2ff2467c70d0d9d216e2cf875a882706c43ad402d8676104a013c1190226045401689cd10b62c0c0138a6890b700dc01d8ade8f43167c53a45719dba1a1a209c8bb08250326064872b0ed112c62b884b113e2336236ac59f176515c642d85710a8215242664571896217fc0f8832b13e2154c3d08b8f063a044c08b809104c63ce411785490a823d7419c8325065e0f542af8f6f0352014c46f8149031a15c414990250daa233a46fc18b037e3bea3d0c85b11be044c08b87a10125216e46f81f1064a0c7401a82b3096217fc210854f0a9210fa36ac4b113e21b52425c84b0efd214e108885a8dab214c36a48e986721dda46fc8df06d6238619c8113022e00043e08ab106b5237e2588113022e237c04946d588822ffc36a877e91bf234c7a248a391462eba469c41718c5233e46a8c16862b0cac19285530a9215ac1d58315077118ce0218f2d027d12c6258863303e2233c4698cb10672153c1958113022a0c942a4832f063a045c21c822718aa085446f8c8b180a167c06685330f0629c43e08baf085e08bc66880950dce11045cc48df8c6607c425888cf11a632c42a4854f08720c94195822718aa085446f8c9f11c2053c80e48e18672201c7f248df993e2f7c1958115065e045c09c81530306286246dc15317c1236621389f291ab228c59d46338962044c08b8091012608bc22083390c66167c255878315de00d2469c113022e097c04848cf89620d4c26fc54f0a82044c08b8473012512c626f833b0a9e152421c84b1189a229c57c8c4a914f0e147a244b183e20c9419582270a92153c21c84df0a82046408b88a7042a10ac4f68a29119e31d42648035052607e43be8eff024e053c25848cf823227b408a8a710aa615245f8802700522c3c5a681a10771229e26f8215114d231e19d8411117700043f348a783e20c9419582270a92153c21c842b022604545388abd017e02f47df44df8226045c66f84df113708bc04847738232045402480cd1371137e26f8cd103e2153c1958119022a0c942a4843518aa089c5d78215085e1e0c53889ed0f660d140148c0289bf31543b9889b09bd228e2cf878289bf153c1958651175e1df477f83850ac6137c2c38c9f029e3f923b9c1f10ee501d6005807490c7000446a482f8226045c431402d8232044c41788a3114e00b44e3803d13b1229e08c8113022a26dc01e89b29147044c08a802b007200a451c482f914600a441748a3823204544f0802d137d227e2fc8fca9137044c08b84710125225e65d821518a121fe22684511a1501ee2a0855307aa044c42989ad16be01ec571487788a2) (ReplayFast.packedGroup 6 0x1ff42708f59161d219e08688730dda0f9c417408185ae0b341698b0705c20b6452e80bd0a26145c5888b19090a185c43386ad10e61d0c07b8079010201f45828865143d219e16b82cd05a60b6452e86c3021a0c8c2e085c5162a17dc2d58b0b09ca0f843d285b10e7600dc50f481989fa148428a851b16322c4c58886630c2e1aa221bc0f70e7a3c2c39d86c3021a036c21b88190f4a123c2498b09143e0d1c05d8b0b002e00a44ed481987c60f845848347161511f605e80c115562f5c589404b856a1bbc39d82d705a601bc212806906420c8c02580bb002e2c2424483d70a6e1b146098b1487af0b5c16983df07d20fbc5858b15021713dc2d58cdd0779012e2a584a7094a126c0328b1716122c4400a86c315ee16b413d8b0d06b2403c0e58b00806f2c1c17080bd06420c8c07b80f900f202dc23e8a230a9611fc2528b1716222c240408b05105e1b0c58382e1017a042c15a803707e22c043d38f0b01b6012c1eb827b10322bda41ec3e90f4e3c2c06d8029105f018c4ed406980d2287c0358b0e80d301bc0348a20839b00dc0e6805a9013042c1f380391011205e05d83150506146c04d48098a1e2bfa3fac4f107fa0c52148c4a705221942339c61d0d51043e08784930dd918b63168c6487e70fcc33940ed87ea0ee2056c07d0159014e029866f01d90bc616482f104551f1e10485fd1e3d137e17b84de8f5b09ac1c6831508c62b4a3d4c43106291dde1fd8be48ee729347b84633878a06bc31947278ac22f4a384cdf504263812344cdfd1c06112c700401386de004a29ac3cf0629097612e8104863f2e44729842f1b7d0c4610d8d4884ef084c6e9421d8a020f8410e422388fe14ec2a5810f0882088c034806b16262c3c5848b1509fe127c36285370ff62c5c39388490f8609f40778535015a11441be42238a96088c001827700ca1dca13bc00308fe152c08784ff04ee14dc39c806513ee1a244ee42778d8a2c840608c42844711fc087831f09fe09dc29b86c506222c84060822284ef1ce439389f7015e09dc583431f88fe14ec58f8b1304ee088c05e8105063d19ce0ed805a8a6b043c00180650ce61c243b984db09fe1ddc36187a71e1614d40348b09000e276a29ac53500f201f406c8103063d1dde594800713d11dce592800713c91c263848b2707e6277a384c00707de279a339cb23000e278a08ac0930136128408a46379ef211ac1b885528bd7146428f84e68bc73b2c5b5808682e3163c78e416d82da05c411545af8bf22a422b7c3f507220d322aac51b069a0fd423b4553883e283c211454f8bfe3ce22a4c38f0041150624a8472804f009c20f44ef841a08244cb82c90455009e01387f489bf009c5a240d3804e034a23bc02719a509c6013827081ff009c07f441b804e3bc20d9c02703651066013856e834b009c0d24373804e3b5a165c02705950dc60138aa0866b009c53c4331804e20f2195c0270f590c9601384ee863b009c2aa4315804e0cd2115c027045509a601383690a2a40fc20f89470e11066e12d904e8307078c2b283ab0b5e161208dc3451de61ad208bc093022b0a0c05d40cf870e281a03dc4190abd00d62cf87831ee1009e64280cf101215042a4807b099a060c2a7802708f60c7419280350566139c14983308227159c1a7407b990a009c1b9807b019e20240c1811506560c7431b86d31dba046c0cd8113022e0dac18a82690145046e6048c3718ae03341b84117819e202408a86370da63b74195854f03061944228887502270454067802700f6060c2a7854108f60cac0898325063a045c116876704ca225c08d407b80f610940678cd90306045443f80cf10121d7c790840f19d901ee06788090306153c013854108f604541958553063a137c01a841b0ee61804339826507aa11dc43f85e30b3e01ec3ad85e5037e06ac2f588671d951dce0c1854f004e1504067847b09be106c2af86370a92154c1b98567077220240c1811510fe0dcc50b87768c6f033c66c441b8bfe106a26fc0cf0306153c013854108f615247b34477819e31fc47783711849033e23b8373064a0c7426f8035019e0aca2f1c183022a307c61b8c151862030e19d80c289bf15042a484cd099217fc631837288ef1504013854f0306137c23b8c6f06e5137e47c83728307060c26f8d088a7f15c4512450b86761ea226fc56306e5060e1b985630a820c942a4831d1e7e060a265c71100e112c62c5855a88af16342ad437386e6332a1b8c1150ebe1cb41b8439d889a19021b9cc85066e30043b4872b022a314461580cd06e303ac062850b018d0cc66158ced022a178c681432f889e00b2176c0eb11d50afe1b78daa818f03ac063876883cb113401641838566133401a4157829e06ac47841558ea21b7a08cc36b0dcd04560138c66821306840f240d184262172067c0270a9e15042b18c6f1e7e2ccc23b40a58c020ac410640a385620f1a013c02701462f72013c02706d6115a051c02709620cc408c8115022e028c0528009001618dc4d240a5804e0cbc25883310656000c05281830212028c31b40a589620cc40518003004e0dac5fb8c47115604240688ca906720dbc3678ca70dee1c341d586e7073e1094018800700e5028e6428003004e044c08b80a513e2024411780cf01a204240518007115e011a084c119022a045c4da80071409)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c171804b00fa0b6452e810d1ed6142407bcb1104e2126c587834900d20cfc6eb40ab8a86185416b82cd05a62c1c171869f162e170468386950ca63d5c353849b10de2a9c50f405b898e2c4a026c56d0abe0b5c169804b009a2c642bd8af700fa005c58482d914ba04341668b0700b618543268629062a2c4427b84f309da120c040cb0b161e2c4c1f485c280b70b5c16682d3160e0b8c16c8a5d021a0c8415a8c650ca20a44588847f093e287c0348509001609e412380af13b61c843b083d70ff501362b6831700b6013203ec2d305ae0c5c36286bf0d862c5458c8b17009a15b402dc64d175a1ada026c317062a1a4435b86270ada157a025c2d305ae012c4ed832300c5012e16982d7059a2c1c16c8a5d0e7e005c584810d06420ad41f8804d0096287c248805b1556146429285230a3e2c4c58c8b0d1622198c35f82e30b5a1e6c151405b8a7613f429c82e100b600e458683250a362c6458886bf00fa3faa02dc0f90e821cec37587a50626016a025c2d905ae0b4c52e82cd160e005c5848321009a0fc427e810d01562aac01b80810e82012c3758b1707e6016c58a81d70af62bda055c53b09fa1464292851f09c62c4c58c8b11160a198c35f82e3090621ac339408187e214ec27e8539021a00e401b8b0d0e760c9428d8b1916221afc24187a4809b14ec00cc003000e02ec50f401785b20b5c1698a5d059a2c1c19082b5002e1d0c4ed80ab062a1cfc00c80d901b600a4585804d000602ec034834711c5013615a82d305ae0b3458382d914ba043400b874313b602ac18a873f0032036c0148b0b009a13f41918081163214941928aab161a0b8407c83e70e821bac1f981cd162a2c042eb83e481030ad416982d7059a2c1c16c8a5d021a005c3a189db01560c5439f801901b600a4585804d09fa03dc28c851515562c3480a80810e822c5c37583f30af22c5207bc2b505a60b5c1668b0705b2297408680170e86276c05583150e7e006406c80db00522c2c02684fd1626198c07b84bf0f7210ac58740f785ae0b341698b0705c60c8c3fb87db13f621cc1f986ab162a17041f2404d862a13f4485804d01ee2aac28c85250a3e2c4c58c8b1105c6198c1f687f70fb61e6c43982a10ce61b5207bc31509fa0b8401c8b0d06560c9428a8b1116322c4c35f866307da1fdc3f887db0dde1e9443980f7088e1aa21f6c4bf08161ee45874019960e297418a873f09fa1cbc434873b0fe200641f68aab05c200e407b8b0d06560c9428a8b1116322c4c33186a9089e12fa1f6c4fd0a32149421b8b1280331cbc3f8873b10d21ce45838a5d0e7e13f408683ed1622006455585190a4a148c5898b19161a1afc17186630d520f9c25f84430a6d02ae16982d705b229741668b07056a0c5c29d847f0946125c252852f162e2c4450f827d08fa036439987210156201403c810315551d1600180648e870c8c51a473f817a030455585191625106e3f884be87db13f4583851f0a262aac4dd801985c203e200bc2d905ae0b4c52e82cd160e0c8415a83230a8613dc27984ed16162c4c060873d0e661cd439086eb002e106c52e8b0f143e01940018019102a2bda00bca5d1616005c5838b130182276c0148d42802f01a405d8c490006005c57b89db00520fb40eb805c8e7b036c06c802900d2276c20dc0170175012e05682d705a613040408b0d059a2c1c17082d914ba02f408682b50e7a1d0c785887301b6036440c841b161214bc18a84f709e62c2c58780290096276a297c49d094a01a220dc0ad05ae0b4c16c8a5d0dde1304361810d0646123c29b83f1105d02b616b82d30982020458682cd160e0b8416c8a5d017a0c8c269852f09c2136c5878b130a2a106c18a8b110942127450f8b0900fa09f407b873f0e4202b4001800700ca276a260c2d7059a0b4c58382e105b2297405e83170a7a130427284db16162c4c20083ff07ea276c58a8b0d007203e43a088291f2a17042e28b190cda1ae2260c2d7059a0b4c16c8a5d0d020f7c08584251216167c10ec8350c25042e58380bd0d86043415a8b0f09161e9c29b8f0b0dde036401b806881030b5c16682d3160e0b8416c8a5d017a1b0c08682b50646042c5888081043a1cbc785873b0fe203e401c89db00ca000c2608b0f09161cc43d38a1f07c6005c58444c185ae0b341698b0705b2297405e841b04e22c4c28e84379632198c260408185a60b5c0858b1105b229742708081092a2c3a10ec2d305ae042c58882cd160e0b8416c8a5d017a1b0c0868321056a036410e8b0f00d2122c511803700f2012c40489da843b0b4c16b810b16220b3458382e105b2297405e86c306420ad4279841b092a09c4589851d163208742498a1f144601e42338436843b0b5c16682d3160e198c17082d914ba02f4086832310ce08743558b0b0b82171458a83e58b5617da085c2d7059a0b4c58382e105b2297405e86c3021a0c84191848510ea1cec377887f0b5a1e9458483e707ca0f844ed8b151616019408585ab09ee1d1243fc32306420b4c16b82d914ba0b3458380bd05c221d439f87ed090a0c5c27084db161e2c4c040853b0942127450f8b0900fa0d5422c86150c2e2c6433686b681030b5c16982d914ba136c58984d301020c5243ac4850d86043407c80f7007201e403e89db143e0194001801716120f8c1aa837d0f8a) (ReplayFast.packedGroup 6 0x5c58c82e300962c5c24f83150ca2145430a8b0d009a2c542e28f1110e220a42f485ed0b26076442a8af70aea3cfa026c5ab0ada3cfc42a404b85ae0b4c16c8a5d002a136c5898527062e02b45eb8aaa802f0b5c16982d914ba005426d8b1309ca2c2c2708b0f01fe127424f84a116122c5c50f8017162a16ac040401784fa0c5c16b82d305b2297426d8b130a2e19b435c86b70c2a170429880ef109a20a42f4859310a9005616b82d3002e013458a804b06460c5c00a804f0b261a3c2b086930d720c5458c858108fe126458885090c7620ba027c01505ae0b4c00b8b09009a2c541f7804b00fa0b6452e810d059a2c1c15a8317009e2c5c02d8b1901560c5423f8499094e127c58880690a1203de29b873903ad02ae025807d05ae0b4c00b8b0905b229741668b07056a0c8c27b84f309da2c2c5878b13091202aa02dc3170d721aec348864d0629013e00a82d705a6005c584804b00fa0b6452e82cd062e013c58c80810d721a44335831518c60ef45838b1301820c5c35d848f021a0ad41918b0b107a2c4c27f850516222aac2308102809f0b5c16980171612123c025807d05b229741668b07056a0c8c027831509ee13b458580ab1625013e16b82d300b60b3458382e3002e2c24247804d162a0fbc025807d05b2297408682b506460c5c2a1810b1622126c50f806901ee1444555808f160a18640278223908e3c2c0ebc47d01b103de13e810d0ff619d439081db01ee02ba085c5090c2e1bb443986a90ca61a5202dc2d705a6005c584804d162a0fbc02584f304e20c5458884a10a12185c2d88a1e802b0b5c16980171612013458a83ef009601f400a84ed062a016c50f81d70102042c58c8b0f04e2127c5888b170a12185c2d841d788fe170416b82d316120fbc16c8a5d021a0c5c2c9868f1a0e17a43268499105a1adc58886ed0a122c62085c2d305ae005c025807d009a0054276831500b6287c23f85c116122c541f782d914ba04341668b07056a0c8c18b808116320b8c08584990d2a2c443298509184d042e58c82e30b822c2458a83ef021a2c5c13e8f0703b6276c032847d00061cc202dc47f0b820b5c1698b09162a0fbc16c8a5d021a0b3458384a709362c5c6838b1101022c6417185090c2e3daa00ac0150b82013400b82d705a60b3416c82b506460c5c589822300b6075c08584a71a0d088e2e082d705a6005c584804d162a0fbc025807d05b229741668b0706420ad4191831509ee13cc5858b0f067e12240558b190bb62c04054882d0e6e1e744fb837f00d2000c05d41d785ae0b341698b0705b2297458980c10b82005c584804d162a0fbc025807d021a0ad419183170a8611fc02d8b0f0216126c588840b09fe1a543d286530835042e5878b0714ba2c4c0608b09162a0fbc50f8069044627dc5888735093220a458b8f950e6203de3a289da80b70b5c16980171612013458a83ef00960b6452e82cd056a0c8c18b8271021500562e082d705a6005c584804d162a0fbc025807d05b229741668b07056a0c8c18b8b0d01ee016c589801509e609c418a810b962212841118a1e81ef0c5c3478c0b1e72341c31386b680b702042ee4015961e12241f7810d0a021bb429b882d0e721e7c7ca89f715ee276c034801517c9013602582d705a60b340268b1900b6175c0c640ed8116288a040c4ed0cda1a5202dc323062e1ae434785f6809b0b5c169804d162e012c1668b0706460b8c040831500b62c2c2d585f70b8203b413884a11622287c28486171e2231cc02740ed86460b5c169805b161616ac2fb85c10096020418a82cd160e0b8c00b8b09009a2c5c247807d05b2297408680ed162212a428486171ed63c441f183f110de2c344ed88490c9609ec57b80150eed03b616b82d3161e16ac1668b0705b2297415a849b143e03b430c8b05011e2aac05e87310006001c3b089da81db0b8c027884510d21ab40768b0c80b7012c040831500b60b5c169804d162e005c58482d914ba0e7c07b85110a122aac588827109362c3c034833f011e2c1430c8dd901f3158c1a440f785ae0b4c00b8b0907d2012c1668b0705c6013458b848f00fa0b6452e810d0f4a21a407b85c11e22185c30c8b11160a09c4085808f155503de07c82d905ae0b4c52e810d009601f400b8b09009a2c5c24783e90f4a21a41cf8081062a0b3458382e3064617dc2c985a703ae3c4430b80f683af0b5c16982d914ba0434025807d002e2c2424783e90ffa1f4435085b1143e128458781cd867e0e9a07cc2d905ae0b4c52e810d009601f400b8b09009a2c5c24783e90f4a21a41cf8081062a0b3458382e306461aa435586170b822c442fb827109361a3c2d38b0f00d20d2419f8dda8157043406085031079020616b82cd05a62c1c17180171612013458b848f009601f416c8a5d021a0c8c27b869309da2c2c2fb8b1307d217043318503184d016e16b82d3002e2c240268b17091e012c16c8a5d021a0b34583861500b60c5427b84f309da020202dc04d002e02ac2a1861505ae0b341698b0705c6005c584804d162e123c025807d05b2297408683230bee1a3c2d585a71616157c1f485fb01f2073458885090f4a21a4354866300b5073616b82d3002e2c2458583e900960b6452e827109362c3c1a48a1f00d20cfc2d886a51bb503e616b82d3002e2c2458583e9059a)) (q (ReplayFast.packedGroup 6 0x1294250854b0a8628041da4123859206ca08cc4a30ca1043e2c38b650b05043628d84768217158c083c70719ba2a8c803849509e2146c2b783148207109c7e3821306862b2c3d8878510223b2430d861081ef0bbc09b813505020b2a077c49f197903b624f84d481b722ec20740d982920e6458d8021080225ba06bc2e90942219415d40bd8b1a1b5c42c8666816f15ac09b8133041e053c56a8c5b015b109408c40ab87463282053c1fd03fe3bea047c25505560812040c1eb00bd01f60f5806280f7097c07a80699f5a026a02ec46b009d016e02d8e1508d63aa202dc46908da3832027c55d04d2108a026c2570299012e0f68281045500de156867f05f6083200cc51507b1005e17f86b6802b0abc115400785ae0b4c16682d906420ad45838a5d021a00541ef854b000e2c3c2708019002e276c203840507f6100458a8b09161a2c2c362833f006e01a405b80bb009a000c3fe87c506fd00de16b82d3002a005c4ed8007161e101c58a86c5062e0ad419082cd160e0b6452e801909c20f7c08680f705ae0b4c00a801713b60fec586840516120b6452e8007161e138429e82cd160e0c8415a83170a1a141c2808b1916222c4c336862d16b21adc58b8b050c2a09cc11180ee802f001c00a82d305ae0b6452e82cd160e0c8415a8317002e00dc296804b16120ff41fb840316162c3458a80290a1a141c28081db16322c44589866d0c5a2d6458b8b0504e611f416e80d680970c5c15a832105b20b4c16b82cd160e00540038017006e297458784e107be11f406c87330e6a21243e8804b161a0fd45858029067e0ea2025c0150a7a0b4c16b8321062e143428385010a1e2c645888b13155619b4316808f0d6e2c5c582861504e603ba01bca5d0032297458784e107be043401b8b150d8a03da01bcb0f14ba100c1ff8b0906962c2c19f80291a95005e18b82b506422c1c52e8019161e13842a583df021a01a405b8017162a100c1fc83ff16120d2c5868b0b067e01340148bfb009614da00bc0690642152c05d8003016e01e418b82b5160e006458784e107be0434362801700522c2c1fe83f516122c3402687a50ffa1cec3f487c5006e2aac0458b1106aa0dec2148454809b141c2878b1101162aaa00bc1db161e13841ef805d0e063c2c00b4019961e13842a58489091612342408b09162e287c58883fd07ee1014201862d16162c344ed8b151632171400c873d017a03b455540198e6a20a47ca4007802a152c16b82d30642001c58a840307fe2c2400c848f09222c5c50f85d50ca1006616c82d705a6297400a8007162a0ffc58584e5080e276c01483f9161a100c584854b07be15141668b0706420ad418b801900961f5402687c9067a0dec295835500b62c4a026c8dd0029012e39c801788fa036a003c0150a960f7c16c82d705a6297408683210d8a005c58984db000e10041fe83f513b62c24586850100962c4424183550ff61f0c00c837b067a2372025c2d705a6005c5898015000e0fd4586850107fa2c2420089db059a2c1c16c8a5d0182136c362854b0a7a0f7c2a2810d062e012c58b848f0dda1e9441687f11f2a17042e28b190d72194c027404b85ae0b341698b0705b2297400b8b13009627dc00a800707ea2c34280840113b6136c362854b07be15140868321056a194431684390c2a18a458c846d05c61714174824f1ed6029c50f404b85ae0b4c00b8b13002a001c1fa8b0d0a020ff458482d914ba136c362854b07be04341668b0706421cbc78588690f4e123c58b86510c5a18540918b18800f0b5c16682d3160e0b6452e80171626030426d801507be0ad418b8b0b009613fc280850516222c3455583fb07ee276c584802903b6036c39a86eb020e01740038a1e80970b5c1698b0b059a2c1c16c8a5d002e2c4c06084db0d8a00541ef810d056a012c58b84c1155601344ed802900f6036c7aa8b10809b0b4c16b82cd160e0b6452e801507be152c36280171626030426d8545021a1014584848f0f4a1fc402684bc80f71b14086802901b63c2c3d390390926287a025c2d705a6012c58c8017002a152c19086510c5a189c2a58545084610e2025c2d7059a0b4c58382d914ba005c58980c109b600542a5854506420b8c331850300962c5c32886150d5221b43f9804f897e013620484388097140c16b82cd05a62c1c33182e305b2297426d86c5002a0f7c086832109822aac02588730dda043c2428a1f01da2c42025c6a90c2e1864588808f1609005e00a854b0a8a0b6416b82d314ba0b345838017162e012c329868f0cda2c64171804f16161394026805b9622105421c404f87be10041fa89db161a076c28681e680970b5c1698017162e005429e83df0a8a0c5c025840107fa0fd44ed8b09161a076c24786950b2617bc2638823081210543f48b1106aa141c22986150c2e1adc58c404d890a1b1400a83df0a8a0b6416b82d314ba04341668b0705c6042a025c2d70bce00542a286950b76159c46e40178d8a00542a280170d2a158429e854500f6131a00bc321002a152c328861507be151416c82d705a6297408682cd160e194c336866f1e7e2c64631857305c610d45848409082a2c4424185090d5221bc43987ed0dda114c272835516160fd4586401585a60b5c16c8a5d059a2c1c190801509a6149c29884e109ca136c5878b0b1626) (ReplayFast.packedGroup 6 0xcec232868908ce38346ee809f1a5e030412080d91ce5030619b83391d2e37741cc80d9030639cc72a821b14c2053c01140bf8672377470683371d2e07c411e821501b2060c13382291255020e19c8ddd066e0ce474b8113067611040418645017e0ec41d7831508ca1a242338e0d018208f447c8e88818302141278622817f0cdc19c8e970ace0d4445a8339066e3a5c219837907c2164c19b833b0866105420b88bd09ae14041d387cb0fe212f405f80e1115102fe05f80c1115a3fa445840838672335c66d83371d2e164c19d88c10d1a10942198415117a043445a84d707960f8c45b850107c2020c1d387170f961c343f88a43097a3a2405f8fed11590f8e19c81130a360c546b383fb005221e21e5c8b5082a22f421984250b2601cc3878f4701060de645b832b1681020e26b833706760ce4220850107c20e9c3e587cd0fae1fc43d383cb097a191c02d80eb01050436460868d082a22f42128339066e3a5c2b38cd719b60cec22083af068e11dc08688b309fa119428e868908ce22dc24788c51c1a0f8c30c8379010a1f1438b87fd0e1a136c039468d867222e430388c31ace2e9445480cd1c5d044e24b849502260cdc19d84bb08b63a62344ceb508c63aa233ac23d0da919ce0d08ba68cdf10bc58e86b48cd717fc18a833108ce108a333c2290bfe1be4051832105a6114a139cbbf0fca339a03fc02d00fe09ca31ac6351db1198e214854c8c6709043198c928ca309047bb86339e921892099c13304550a160248632823312dc142811906cd18f632882910932025a31dc34f06360d322dec6011ed90ab630082ad078e0d5c17d8f6c81c7038c16c81a30b7918a65da858d1705189e19d8e988bef0a942fb4617835206320fec55d1db23c7c10641e983fa06ec0c681e90bbd17de167818c825f067409745ef8b1a1b1a1aec55d054a0d722f6c1b70bd30a9411545a7884e1a3450642c58b4e15740b482c502960a7c43245e3866e218a2edc20f045e015a0c2c415030a075402a45d78c9e08b22eac20f17c1173e4258c3c8af7109c168c79515950b167db8169003907861b58298803b008c00e81e114690a9e18b8323054e15ea121c2d105a6090a161c44b06263c9480441bb96b2173a025c22b058a06ec0a4804b0585173e76d836881b7112c21580da810f03ac22680868b8705dc2ad45b188d2013a216c2130da90a86150886086db10b41b683428b5b1b04361860e880b0dbc20245ab900e32622d3c25703bd14262848208888f126c22342f1850e0bc223ac49708e913be2b08aac82db05b40a4435d831a0c74105430986720c24043871b0ebd0c2619c85330f820d7401e87a083bf077c2ae830909dd16660a686cd06d114a61e285288b0b090c5db824b045515ee300820d0cfa082c169827f045515d6215857287070e0c22d83668ae70cec520456fa0661104215821b19ce15b43ee814f0e1a293c52a456d9fca2df46734555851a247a2a1ce8b0a7f12e474943dd8aba0f74208453786761dd2295c23b0a5514d621584d90b321104322868d19cd14c63bf8ec88a5f158442b415582aa299a296ca3f158114ae5b88c3c8a4f08ec5314525837a08aa07dc0fb00ed144e0c987888a231d7c3888ad48a1b32042c0450985960832270c3b7077213c466e44438a2a138422184eb1eb9014e27680528a0f0ce44094437867210da15dc3390575035e30180d68a071f1c102411f80f2047a271c33b1701131e2638ba68547138c15140378c0200da272c3390961138e2b1856e82bf06dc0af44e1893a1fd226ec74f1dd1134e19c86fc88330e2420c44c78ad62cfc7da85be8983095c04b43f187e20eaa06dc33b01b512fe0a790288953064c64c42fd85fa0bdc04841ef83de17da253c51b0a3a1792252c3c51d71128e28d851d0bb912861fc8584892708e411d8ab4891b12345468e4a87e71fcc3f5431187e60c446ab44918d12124473b844d1d05124622784511ce9123610982151b75122e19d81b11f9112061988d1688fb2e4c3d244618a3a2cda229c0a71df60bbc131444789d6144c18a444389d614542644437878a163c2b8835c886b11a41b04421906207e220dc21303262d1c59d4397872e1b9c250801e8817096c0cd846d00aa101a192c81f04b20c92203c6030c850596289816508f5101619b881287e708541098d4482bb0ffc0ae41778f663c94504412f82ee04ba1f8c1090afa3da20c1c17f0732060a1f7c6010e3d0fb61c285630b02127c45341ed83da174a1f3c3c51fa206bc3ab8bdb0b9d0ad61c282b4875b0eb46d8842f1c110eb621584271b59073626e83e903990b8e6df82131ba1016635f82e3075a01621f2c60304ae0c9410443d7892e126468343bd8a7a152c23a43a98bf618da1bfc33b0a7d0dee02b832585960f1a189c3390ab50bd631f863d05ea2e12165c2c9132e077c16542e98846108423182e188660c52165d00d04550aee25883c51a290ad62b183670aaa0d92151c56302190a8622e80b1012d09f60a78bcc84f70f4429a42738de60032134c44b18420d747ed860b198d093e38e8842848f08f478d42238482178a099c179026507b63dd835c82cf092c0b340d982ea0362020c04900821b4a0f5c0e90882026a0f3c46903b7108c20f8369207e14542748fd9062907662c7855a83af17ec23488608367))) (q (q (ReplayFast.packedGroup 6 0x2419c83471c5e377401c84e71d12107421280e11a2e3aaa070c21506720a6c0fc8783007b1c4c7868d6680730edc00483cb068e0f3c28c8b2d09d60ce46ee8e2f1b32359c0708349019a235c01c803d10fa25bc46543cf89d60e9c7b343cb868e0ce46b3840107ea14f42a28e2f1b32377407080cd11ae21f401c803b06923eb4465400986720d1c1db808300d60f2c1368545080200240108d2e87970ce41a383731d56020c7528e2f1b320edc1fe8497073234bc34183cf09ee359c03083ca879f0ce41b98eab01063a9434183150d2a147c23388fd01d638321a3c3b7070a0edc1a3806b04da0f261ff902a868f0da41a383b681431a0c050434786ce0d1c221841c876f0cdc1e483f5076d0f261e48337076f0edc19d8e99074a0ed21e4c337076e0ce474b83fd06c50ede04183b6874f13c43d443a589d613c420e400986720dcc755806b1d4a1a5434188a112b20024483438b862a126424f8f5c870317342e48998869736946d486a11b4d0cce388807685c3238c20e42a38d420a8c4c4861b12990a8e4cf89830c3a2522146cba719fe2b92143c43108390286050899484db3d142788083077108de6f081931a9902e624a82e08143268c2e28972810323f432b890080fb0ce41c08e0c80d70a8c0a78083066e110403584bb1d36359422d846b08d2381c74f807d013a0a3405c824f010a1c5c38d8eff0eb240a47bb8e5102d239aa03ec08100fa0a8c03584bb066e11ac7038d651b2e02841af8237003e34b211bc337009209b443c40a180d60cdc15184bb08d235946cb80a10372012411b40a180d60a1c220837300d60a8c25d846308d20cdc2358e0701421a7c2be85dc814312ec19b8e9f029e194473583650afa093c2f08017028a2532040c06b066e0a8c25d84691d3e11ac7038d6501060edc6cb83731d423a6c6648ccd07be0ccc6968081009221e444880a1074a06e42e083cf112a0d2c351850f114a0c04440434b86720f220dcc3371d3e0dcc7508be303710cce25d838b050e0fec4e5428786ca12ea035c2a311a601aa037ce110d06385a035c06b070a0a8c035834f06961574557836507ea2802035c3a719ba0e9c19c8d671b32020c75283731d5634bc040804900d61a0c450406b91320dcc0418339066621f46ee806f00d6222c43c82871f310e9e19c8d671b32020c75283731d560a8c21986950d060e9c69780810797012445043a78732158c19c80831d4a0dcc75586831bba155c1a6817f073e39540c9821b0b490e0619c8d2f1d4a3aac34183371d2e10cc21d86951bba027c46142a386760cdc31383391d460e14151833b06720d947514373822608941b942e98a8a152c1744373866e0ad431342e988720dca112c11308b6118c11282e904d60c5219ac0eb11cd0ba62ff811308d2118c235845b066e11042a284c3066a0ba42798e9f1c0e19dc33e869f05261dcc78f8e86844b044c23485ff044a1514261838109e60cd21c0c67d08c219da1b9c381069d0bfe1458c64844b044c231846908d617fc0418337074e10541e58fc508c21aec3368f41062e0c6431682ff044a0dcc74f8e071d0e08f422342ff82260f2c7e2846308d21aec17f814d010617fc1d3866d082a11ac63183e08797020c2ff811308c611a41d384ab08d611041e583e3082a044c22d8463062a0e041a583f519710f8e2ff867905260cdc7168e9f1c0e093c1f143e1866e381c74f8e6b04820f843b38266888f25244a5860712850f8e3948d9687c3252c4a1860d12550f2e04185ff022611a423583371dca1a74121831706420994631855f1d3e381c7438565047a3944109892a874f3be42308db887270ce40c98d6687130cec19c8ea282270cec19c8ea3067217fc19b811286930ce47178ddd1ace038406688c88227318c74b4007800e1a7205fcbbf04221c62041c0bf066e189c2b0854f0abe02fc19b8ea10226020c31384691d3e11ac70384630c063a1c11e8389096e319418c828f0d6e1c9c1a44389866e02fc041862708d6381c2348e9f0c063a1c11e84171d42044c2208d071d3a2f8c3508ac7133e25fc421860b17350de60758e2c86933a74350894c84db027c6ea4113810602fc19b835f022608de8038d2c8227020c1c48337017e359400180830c4e11ac70384691d3e093c0898561021a08da127c3370c4e08bc120823d1cd60dec7434237817e0cdc31380830a9e0d7c11b80491b2d08de05f83371d42020c31384691d3e22345ac8c0b037322943508e9c821b01945f287610652339205fc083022602fc1d883af062a146c65b40bf8106159c766408b819a3712041c33b0672020c7514029929e223c01488d08107044c19b83391d2e159c04180bf07be0ebc06081b906a20ce4697809d19ae336c19b8e97084a105421d9047208a377459c80790116015c136828d00b63a245e68a43042a39543888713126a24ac48188e5127224bc3a68835046e0564282864709ae20747f78612817f020c19b83391d2e044c19d810d08660c54232868908ce035c21d80bf1d11043619c83371d2e159c1a88083066e0ce474b811306760ec422383150112119434484671d1202fc519408381060cdc19c8e970ace044c086824f062a0ec41a8424f866e0ce474b8567075e0e441a4410d86720cdc4698e9681830ebc1c98b408107020c19b83391d2e) (ReplayFast.packedGroup 6 0xb8201ec03d066e0ce401c8e97035239ac050805d16b60b140b48fb70b2a16c40a581bd04c9017619b80391aca06a4735806d06723a5c0508d2d00ba01ac234813d1b2e017c02481b880bb0cdc01c8d2d1aca00f470381a91cd601b419c8e9701420014027903f03b601942fd8e9f1b2e093c024888d110a222408c8145034206fc087403d866e00e40d48e6b00da0ce474b80a1000a11ac02e836916662d6c01e83bf1d4234b474f8d9703d23594024804311121bfc0df88210ba63a720f4ca35061a0d8a0d4c337007238b419b803900fa001476587591dee06a47438bff06723a5c08980a1053603e475041a98226001419b803900fa3b2c3ad87130142327421281a90ece38b41078d651e1a37520d4c33700720284089860306723a5c2a983688227001419b803906723a5c050844108d211ac74f8e07044638b40758d9680fb0cdc19c80391d2e028403e846908d63a7c1208e0680fb08bc19b833900723a5c050807d1d3e090411d8e071d0e344464e80a309ce03de2f58fae80fb08bc19b8039014217ec321803d1c0e08e47438c9d0146139c28b8fae807b028419b833900720ea474b403980720ce403e8ea50ace03dc050826d1bba10cc0048113007a16fc34c82d91f6a233471780cd1acd00f601c8339001201f475281130152395407b818f007a04a203ec1e900720ce403e8e5501ee06a20f4c039067200f607b8e2f04da3774212803d0e9d01f601c8339014203dc03e8eab0ad62cca07bc039067202846ee820f042a086c7448e550c06015c105856b01ed01f6050826d0866164c3298695000a1a0c493807d030e245a03ec00900720ce4136842501421a0c30988370ea206a472a83ab0866164c3298695031e01f42be81e2835300e41c98128822700e4089418988d6038207fc0bb016a0a0c68840a186760cdc313833900723a8a040c471013501f600489650b422652003c29b03f100160f481a9031201f404083391caa07f411284331bba086c00285930012001a002c189067206a40408225086210cc0fe859300fa00140048ee505660d3416680ff062a0dcc195851d01423aaa166c39101010ace2b18080844b09b40404007925e24dc2ce85a1000e24f20fec18903d20ce472a8081000a002475280831bba086c07f81fd0b920894114893107ee2d02112c18906723a94040808301fe03040d48603193a089473982b30876411c40642b383120ce41128e731d4a020c00281fd0b92020407f80c11a5e37742e084c11c1a027c04c88b6844b062419c8ea5010606a464e808101fe030469781e91caa00246ee821b0ace01f4531822f01463c220fec18906723a94040808301fe030469781e91caa00240d48ddd0436159c03e80050b8224dc11484e7193a411c45f809f1c1a102c26086671e1103fe0c481e90672395404081a91bba086c03e800503fa24dc11484e7193a10cc218831501fe14541c0897083fb06240f483391caa02040d48ddd043600142e485c703fa24c44bb822909ce327421880fe83fb06240f483391caa06a46ee821b000a17047cf83d3127e1454273822883d3062403e8009067207a47b48ea483d30624089859303120ce40d4808100121dac21983ab00fa00142e08eab0d2a1a0c4ca85c90b8e25cc4d183f71f3d06a61c48189810201f4815808100d631ba03ec081001201f40408385000a062419c8e73035e36620c4c189035605220c4c081001215f403e4081800a06ac19b808100d60622040c337000a06ac040818982920622040c337000a02040c4ce6b035e365a040c33706763a6419c8e9700523a1c19b81ab029a08bc0a7816b01a23942014c60303b5001619b80051b2e0cdc0028e9d06723a5c19d8e99035602047438029031201ac231846908d6052474f82671c0e2afc735823b06f2239a0c4c33701023a1c0148293066e3a1c19c8e9706763a64004818906d2013c7168d6507a2157c599880b0bf63a7c0d482b305920b3478785bf1ca2106c74d41a9866e0cec74c83391d2e0bbc4cb8d111cd6381c120833480530cdc19d8e9906723a5c0c68e2d00520a6c750810d844a03e60278b3280530cdc6b283391d2e002407c903f152600a207cc3371c5a0cec74c83391d2e11ac7038c5305d9020619b83391d2e0cec74c86030abe02041e38357031a04b42fb804f0b62020c1b981e90351020619b83391d2e0cec74c86030abe16c419b82b11d420a94716833b1d320ce474b86030c6e381c0758fed0abe03e425584e70106118c34b81fd010103e619b8e9f052638b4075833b1d3223d41ed85e50aa61104127872881bf127424b8c9c817314e429d84388053037c014400580122c6c00240a98342131a002c005001201f62b1834c800b00242b1835100720cec19c8ea31d4e158c59980091e2600e419c8ea5072234bc07c833b1d4610cc18a84fd035602e42b18eab0d2a01f43418079130a02a40a489071ce6054c09d8e5512962f34667904704fe230c113800504b6043445040a98012259419d83390afe15f44ce8995090a0fac05484550fda209a05cc33906763a8c041837304da02e4233807c84db158c13640f9872a0cec19c8ea30862002407c426d80120d4208bc25d063202ea070c117013500e6769800986760ce41db80091d4631bc19d833900123a8c1db806b07920edc1c2826c8013)) (q (ReplayFast.packedGroup 6 0x37e71b8e251c6238ac3018161067a093c06f814f0399037e71b81611c560cf40428e3109ce180c13c860301be218213cc0231f622182127c0851c6208bc12082a11bdd0586690815302c207360a087531dfe0aca0b0c0851c6208bc120823b1bde38ac64e8057015f411c04b4085810a3dbc0e640859c360bb40e684411c620b34127846d04b237bc71580851c5a03646908db5177e3d1c3bf8bae810b0b340e682591c5638c42368def017e38bc30a82ed0272110416a800304262d54764885d03a21dfc3c1877d1e8e1ecc400808506da09e40b087650ec61c9442680af0c9610bc30842d5859a073412c8e2b017e38bc17684411a420dbc2e7424f9c360b340e682ed1c620b541278175096e084c17f82a30abe17fc71c8ba30b1a0b6471a42a381b20a8c71642ff800a19c2127c0051c6e386c16a82cd05da11047188d21096e093c7168c630bfe38e43c98e351b6a2b74429858d029e0b661858e32849f0b541098e37017e093c71742d5817e38bc16681cd1c6238ac1f282d902ea036471684b705aa161c151c2a315390b56220836b01be1c8c23d842505a90b667188e2b0c0638dc69081e7017e38bc718860305da11041b782d9172e1c8c3058c1c859b073460682cd1c560bb44298db4849f0bb42208e3105b22e5c12785ff0f7a38e477b883f03ea198431242ed85da07341178f8e85db08bc16681cd0296053c0028e1b05c338ac1098be0849f001412742d9800a02fc717836f172e1edc76e8eff1de61a1c09483410507166c14142cd9c620f1c301810d03990ace7f28db4839b38941598e2d05c238ac0e68e310bf6318a0e6c00505b2158c71882cd1c662ccc71c858d03990b3616c82eb1c3619cc05f8e2f05b2158c220820f05fe0b3429842eb800a10b2170c2b305970b2c71642d99c620b8471582cb91f238c2159ce250566159471890191c620b2c71582e10aca110405f8e2f1c6e0bac71a8b331c720bb469084f902fe0bfc16c830b0b1a38ca176c36f04da1c8a175c0051c621e4c59742e1847608e471b846d1bdd0b3676e82cc85b3001418986870eba0b36768835b20420502165c16b1c610ace1658e371c3638c42fd82b28597386c7128e31058a38ac1658425082e1c1414142cb9c3638ac11d80bf1c5e084c530814f088236d4114842f14da2d0c3918a9d096e0baa162ce310c060ace79c8e33054729b46da4283953a157a136c42f1b69097610886d4849f15c45cb4225997e188a111cbaf1b6907a60028bc282d3180c31b40bf9c6202fc715860302d2079e6318e2c82d338c405f8e2b02d238940f38f6f1c35079e1bd822f0052110430186371bde3ce442b8d211b6a086c2178bbf15aa1c3438b416982d2386c71880bf035338ac0b5c6031a1d05a671880bf1c56180c31b8def027205a471b84690e0e06a469041698c0618dc0b440bf817e0ad471640bf817e386c0b58f6f1c4905ae71880bf1c3605ac6f785650472079c2ff8e3903d2163471981fd834207da0f4c005047207320f3c0bf1a1e386a0b5c0050aca11ac31b845f06e20da42fd8e39077e38dc0f38e2502d63e3c79b8ee10356160c19385d91c69079e23586370bf638dc1b483711c720d9c1b5845f0aca079c71a827b074a354c3cb8e3303422ab20f3c0050476163c0e6cadd1b6902fe71881cd088211ac2348def1c6e08f40f38e2d0216348405f8db483cf00142348e3708d637bc11e844102d238940f3855f0bfe38e4109879310ba29f471a41e7888211ac2348e3702d238946f7823d0ac230f442b877f1a423d1c5df8db4839b38c40e681451c6d073671880050e0e348410985271c4a013c1b483bf0abe17fc71c81cd1c6a079c33a8dee83cf2b4c1c68707023a04140c441cd800a163c19389530dbd06e6002885a835300146da8e251c6206a438881b910b61e8a0dcc22f047238ac64e8057084a2dda0d4ce2502a61d347f24127800a109c09386e90e9e1d3477f8a9d1e4a204435a8fcf1eca196c2af86011c7105a66f78db5048210bc10d86e914c6298454e8d21029e1c1c1c784410b0e191430888390c4505162fd81e68287097c68941139a0e302c322861e821f00142cf410d85960822050c46b0839020e11d82391c2901f60028bb880d7073419f87ce80cb00147ee403d84ba024a01cc5210c6900263ba8005807a0cdc19c80391d2e0284004810f021a3a8403e8e6b000a020c035846908c611ac74d8149029604f474f86b3037a3a7413286a10642259c34b8064800b0cdc01c810f1d0e0434750807d1cd60ce474b80a106d20d9c0ed83bf0bf63a7c002822f18d2052c0a68e9d0afe2bcc1514005866e00e46cb803d000a00247168d6505362ffc3bf86fb1036010c2e9802b1d3a06fc48e410d866e0ce401c8e97021a028203ec00500fa0cdc01c810f1d0e050c14d8e2c821f0cdc19c80391d2e02840878e6b022600a2087c0a10c0600f419b833900723a5c0048029064a0dec041837300d63a7c5ac824b04a63a6c7508149027a17b40db8e9d041608ac35082d312ce01962d189a2807b0cdc19c80391d2e02840d48e6b007a180c014832506f60dcc0358e9f16b2092c1298ea1029204f42f68e9d04161a8426f891a807b0cdc01c8e87066e00e401e8e5106723a5c0d48e6b014237545bd822f18d2052c035805d86d240fc00cc3d90032) (ReplayFast.packedGroup 6 0x5d4151883b0449020608c8025004208bc71b8103029e05d40778d211c56095c6f7844f0101040e081817f1c69040e00480210b162e8c54e85871e620dac0818e2a839f38b470d80250042073c0a781e71c5e01940ba8d2083cf0024012802101de38ac0ef855f0c0207320f0c0911b9a025a0e6cba30399073e0a58024810309cc6da407b94ae11c4040852300f505be52580f501e6066c0b782f0839b31a471a41c98ac600940108c6f070a11046da856d029e052c08c8586830b06140a78025004203bc71581a98bfa09642844185804200940a5817704b21d3c3c18183906638aa0bfc13d004903be213821315921eaa056c72705ca0c2a012c005001200846da802501de15ac056875f1dee3c8479f8d09158238e47158665153100060028000823719cc08481a10afa3222077c0ef1c360094712802119ba042c2128e2f023638ac109817f1bde113411c8b6282ff386c08d8e2b0426008471280ef004a337421285630732000c2048023029e36d431d87491fca291423f82310e9a124c4284023804602c431d4173800a2e82077c0ef1bde389470d8d21023638ac1098a64823702b401280f78ac63422077c00501de38ac70d8db50422348446d8e2481df001470d8d211c4a054c05685d501e5035e58d8cdd030613c418d854b077102b60568e36810b15ac3728084815b02b47178db501b60082056c2b5004902162b58b49015a3cf2012ce25004238b401280f7010a36d406b8e2b023638bc10a90231bde159414b84f902fe0b3c0778227088209fc77e411b800a00840008b6e81af035c04240ef980e33542d34085804238b470d80ef1c5e36d40428441023611340b98def0bfa096c27a90050bae18fa08dc005004236d4213822f023638ac11c8def012e02744678a42810b00840428c0682e70bac71540ef81de38b208dcdb51c36008421385fd045e13d4802822d051618fc2208f27010b0dac04240f7804a38b471280211c6e046c71580f702c238bc2138565169105860bf8f2918261522093c0050da9046e01280f7004238dc27c8db5043e046c06d8e2e82371c1c63284ce81ef386c7168e3701ee38bc6da8021065a0dac225808481ef38b401280ef8e0e0e3c2208db5010b008410d856d14da169c0a78a9d197d00967168e25004a02140778021084e348407b8e2f06de400468780050bf238e427d82151b6903de07b802102ee1e0c11140f78042109c11782391bde264c565809d0e2a290c6da40ef804202140128d211c5a389470d8153084e084c46c8a650d9638bc0f08dee81bf00141034085804a38b47128e2b1a42021470d80d78bfa343a042c021084e17f4042822f000a054c0a08fbd0eb63b443d9868705060d12042c021084e17f427a820f11e61d3c3a68f25102218443228fd50c7d00967168d211c4a008471b80251c360214715823b084e15940fe8d530f1a38ca042ce2d004a386c01080651c5e38b468786011c7202145d1858d1c6a38cc05fc26b0be206847b48f7f015f13dc1da4085800a170c0104057800a0e8c08d4025800a054c012885b1f0500960a98021004a37bc2278f770eb63c945064025800a38ac0a98021084e00943008e3900ca38bc02b8fbd0282063c3ad8ed10f661a1c1a2858d17460e7c71984ef1c6901961b7832c80af08bc01286011c72054c0108c83190e015c2c68ba31c6638d40328ad30136221c7d68a8a80cb17c4010844108de049c10782050a060a942ee8a8b06be034c393828f1a0d015e002842702a6156c35a8bb900ca3c9477f836b06ee0dd464c88f306ce072410c8441081a12b42598232804b00140a98021084e157c54e86e9041e08241178fbd02821d6c76887b31ff61a1a010ce31004a17ec6878020804b00947128f6f0041009600280251c6e08ec4518db4804b38c40d480219c6200842fd81e71b6a00947188085004217ec20f8e1b067a2184077822f02c1009671880210bf6079c0108e31010a38ac02a822f1c3602bc02b8c9d09ce02fc71284e90bf60cf46da80d711c6218446e821b1f5e0e2c1cd8a610a9e13540a7858903de009202ac4e7193a0f1c203851700aa1abc7d740af89ce3274205825b039e136407b40579c6200847158085193a139c05f8e1b1a42015c0578dee817f09640c283c6815f38c40428e2b193a109471281531b6a086c51e4057993a03cc12d80ae8043008406f8e2d01b2386c02b8e37017e38bc69081cd02e637ba0e6c213047a1144670824710ba1dfc005843c82e700140108e1b00ae037c71680851c6205cc6da81cd045e318c4298add0bfe053c5d1813d1c69073604b80bb1f620a1a06fce1b00ae037c0108d13045e36d40b0c213085e29b45d78a9d1c661df451588011571037e02b80bf1c5e38dc70d8d2106de084c1238def0042386c02b8d21042602fc717836f010a037c117826d02c1068e0d1818c82c3084c05f8e2f06de38c43f180650dd21ed43d88e330f0a20442a781f50c26197471c40df8296025c0a7809d0de9015e0108e371c36015c69080df01b238b206fc2c51c55015e71582cb017e38bc71880851c563274212836f0e4611441f28dee804338dc70d8e25004208ec002825d1b69008670d8e371c4a38c4715860302c2037c71683991b6a086c010814f03022984117830700ad008671b8161004600841488c130b11)))) (q (q (q (ReplayFast.packedGroup 6 0xe2e220838086ef16f41ab414181d629da078c6af0bf216bc061c67909da1a72038c0c31b3601c406180f11d16089477b87711d6a05040efceb104260bb46b441418bf2093c2b083771d6615841ee85f1196a0502078c0651d621804158820b1ad2083c17640c380e2030c0ef8da10bf203c46ca838b1b3a318c1308d968717077c06e8da081e3077c6d085f9036201946ce84e51b3e1abc15880f083bf036c6bb40efa0523582061c07101861e1c3f3877b106a1e0c077838b0bf2318c0ef82130da20a1c74d81931ac90f761b5850711d20efc22090270af213520efc8351d1a3a1c2138a0d0ff213942a684411d1e165c0ef84d487170df41c58ebb04260bb46b7438b8ef61e0c3b840ef8186158479f80ee86ef1dec410824f078a06bc0f4864117a208bc22085e70ba2190a077c5930ef61e0c329837707c20df40778cfb19fa35bc1098c3d1676134c1438231046a0ae43ff81910dc503be420875b01dd0df674880db1b9d0dde12786fb0f0e1f041e281af0cd207a43208fa3008a385407dc22f03d5030e3bd83dc80e303ec06180711d46158c0858f3106ee0df46b18d1b0426060a1bec19305fe34c21bbce951a76054c087875b1e7e3e0c76240fb818601c407d81b10f061d6c3a78563021608fc1bb8d611a32054c79f837c86ef042c2b18f3f07be054c2548e8d1f063aea07dc0c300e2158c7988d671d4a0e2c74440c3818603ec6cd40c380e203ec1f183eb0ace36847988d95018635ec109852b0306053c1bb8d1c87c7366407dc07101f6043c3c185671e620f8a1f5c5f902dd0f8e2b3810b1e7e07242f883df07120f8674787711d7d0f7e69587711a6d03ee2b380fa87bb1d6c30082b1014a082c088c22f041e3b2c14381ab022103ee08787831e7e3aa479887711d1101c607d80711aca3a6c0c98287041e084c1f78e8680e303ec6b280fb00e23a5a1edc0d3031901c6087878300ca3a1c6ea82470e1a03341088071058a049c7ad809d1c0e08bc4c98e9e86fb3e0c6b7428382220a1a0ccc21b033103ee07d8d69071a377a07dc0fb044a3c84213841081f7089479082470e1a043c3c1837d050635346b08429042203ea141c4af096a089479082471de6043c41a8783084e0d141a183e9050628342d68c4f1b9e120c36d877108f90df61128f21021e20d41be8d4d08520ac4798821b07b90df61128f21048e3bcc0878835084e0d141a183e9095e12d41418a0d0b5a313c24187fb0f860df410783ee86fb060c1be43d184720a8a1e7cfab048d0f3611c81e887970dac3cb43c98632041204ac0e901290ede11d8126876b31ec61c8f3c8757109466e439b88a20e02077c23b01dd0e4e11d81e8871b10bc141438b84260bb21c4c153070f06e47e8438184820a8a1bcc11102490dde1c3802286eb20343a583cc8583112c1604373835e174a1b6c23b06c708440934327864e28ba177c1bf13d631a45298265062e0bbc30b435d821e0b621adc5f10b710b9610d82e48693043c27243358c020ac40528f43185e092c19a416d855205b203dc25f00f50d1e0878782867f084c143425984b20292086c60104ae043457a433b8376177a025c253049606fc09e835d009507be11781ee8673084c19bc10f10550cd619a8149063b0c740c64335836e237c347822a8663086c178424384861d9c05380a2807300e4634432d847a049a195cac9041105067688edd0d5e050409f822f0356136454a85e4864f3b7410340df845e037a190c10f14f50c6e2128b8e86273bcc10c42f58336096c17a430d8bf63ce2183c0010f690016002866e85ff00142d542f1800a2f820aac00502a90bb6002851285cb001428841d9800a0762170c005096102f600280bc808300140204035800a00d20b8c00502e1032600280c885b3001422b40c7800a031a16ac00511a90b3e00284fa808f001402342cd800a1822165c00515f50b160028aec856700143c942ad800a1e02151c0050f210a860028b3480670014019428f800a1e3a145c00515b90a260028a5e850f00143c44283800a2a2213cc0050b5109ce00284dc84db00143b7426b800a0c9a133c0050aa10976002876c849f00143694247800a1b3a119c0050ed10896002875e8447001436f4219800a1ad2104c0050ab5081e002868683eb001432441ef800a2f220f3c0051e29077e322860e839f16c459941cd85122a0a0e4d02b0d7a0fb47634185889600b20c1c00511b505fe3938df31a0d05be2b3855e82330a4c088c18f0319040e002863081df3b2c0a081ab029e2a2c185869f0c8a188201bcb330bfe18dc13382b10aba18dc01b81111df60bdc2d9818c8103083c3f7403785622ccc2ff8637128e04440e080370be60cc2032c6011e71009615882ad022100860108f6f004900860108005010208bc70d802504b210b471540219c6e02040328e1b0012009463181c91c5e0084715823f1c722e8c2c68e351c6600e60df8038804300842258081045e2dcc6da4081800a386c04080250296053c17081df1e6100e654580391655020600481cd0049019670d8025004238b403281851c5e109c040822f04b2097c7158def042611345b140818042109c0c28e2f004a344c6908a370fc637bc3da816f0ea21e140c14065804238b470d80251c6e073c1178427010238bc225832d00ca31ec1b58d210fbe) (ReplayFast.packedGroup 6 0x15422341d7805200740f381f50c063ce40eb8ec306ba3aea0fac1f5003a00a40f3824b0c063ce40b4802104ca0a9c12e85ef1c210a9e01082650c063ce41ae8e7a84cb05a470b8e8104bb00041c087b508820baa125c1691c0e0f2473541f5803a00a401b81e780e207d40f380ed1cfd079e0b481e683eb180c02ac5091e86092c3d68ce909860a9c1154029803a05a400e80210052397c6c18df506f639040fa8e6108d2104402a41f59bea0dec16b8e408053008400e802904ba07d46cf8d971b42111c2348da305d6163c18941f584ca00841a981f51c26385402d84151bfe0154175822f0f5d07d600087b505660bac2348ebf1cfe0e240d78d370e1607d2175c60306c10ace03881451cfd09960a28e9e84bb00a400e860303ce002479c862883cf18540124029803a0d4c192802903ce36841bd805a83cf007401486030a123f14117844103ce367c15980f91b45079e00e80290c0614247e2822f08820a8c70982b31c2e03e619a82b106ed007600e80f91d0e39340f38e6900e209746e78a6d00a63a3212ec0f903ce38147268e691b2a008412e81451d210976087875b07023ddc22081530e0e34aa0f3c01d01f205146ca802103ce0dc419d41e79c0a0bbc599804f088229fc15140f9803a03e4010825d088e36346d1829b04ca05146d081e700a61b72132c2ad1af5097600e802101f2360c12e837104c9097600e80f91b060974132cda30536099212ecd7b166616c46d0823d027a053c4298d7681f303e41758df51ca211ac1b3837106d6398c12e8dbc85d7008417582d585360b52140c3471945099663481bf027a05141178281029e2ffc3be8eff024a063c0c6899704ca0cee235833b06cd0bae07c801d01a20bac7408213028a0edc76142eb86e21052068cc69027a08bc0a780d082331d3c3c1812502322ffa0edc58d044503e600e802103b60bac72080f9079a398a07cc01d03b600841758e41028a03e2175c2eb1cc60a6c08780350f0639845ff84690bf608bc2cc42eb9666013c2d88441087639820edc02105d60f34038814503b63b0a175c14505d6043c3a7822f047a39fc0a5814f14ce379201ac29b00690f3614d82ac8727163c3fc425d842a285421782ce83fb084408ec29b0641007608e801d1cbe39346c18e41028a0e4c730401d823a007412e811d003a0f346c68da31b3e163c0a281fd1b410f3608e801d079a10b473e81451d7e10fe11d80210536043c7e9442d8b1e040e010829b02050f367408ec1028a0e4c76143839b4607646cf4363885a0ab2196ce81079a3b0214fce9d079a39aa12ece691d263a3c6ca81af028a3a4413581c903df0efc7bc8e04839309040b8411d803a072472f8e4d1cc6163c0a28e6100420a6c01a8df51ef204740f78d1083b7043c3c1832d1ee2084414d8de68393007419c8e9303b23a3a00ec5ff003a072420a846b1daa131401e829f0bfe11ac20f8ed5098610fa0e4c145088e043c3ad83631c9a39043ec8e5e803b17fc0a281db0c6e11041c18d7b1b2a360c6d0823d039235dc12e88531a3a053c00e8148870717fc31b8021070635447028e071bea36bc108882b0e262b5a1c1c5ff03b611041518383045e0efc0a5857706c9114e3c68e5c86c701c473f8e6906c63712223cd8d00e2360a20acdf500e237fa1c1c2a31f4a07d20e4c555144503fe1098db6816b03fc05a415d9da610540ae81c883fb008414d81e681ff11ac56980fe819f15a40fe40b5819e11ac81f8f7901fe0e0c0d38523016a024a1a1c313068509f61db8f83041e09f2221c2c5041e04d40a7817287a31b247bb40f980e2008407c844107a20e0472741d788d2180c684855303ad0f7625083d886c3154c1b043c98482180c01083dd05450b5e12081e880a73de422f846b0ac217c413d83a509de3c4c2db82d700a6028207fc46b019e0e0c01e80ff079202ea21ec1af04d5075e52485fb08d2107c27481d6882b10540e444198496094c20c822b05a6029a025c629001100de3018509028a012a012c025006e02921b0cc9d15c20d8208ec12b0a460474082443b847a0a8a21ac39f1d9d10b614d8020883b03a4020441b85263b8a1bdc02906f611041f4c22f054501ae1f4806a851b15ac14643ff87fe138219ac25906690bd62fe82f4837b06f42f644199e86161205ac817016909fe13f8452882f084c4154415870a158c2fa8c6f08c611da1b1c23d06c50cee0df813d18d215f419d42ef837e31a40a281bb15160bba02ec46b00b9012e025855e803311ac81f8f7918de00620ecc10f03b1104611781e8881b3cfc6f2440784220c821fecb331bbd0fd679f8eb487db0a4418543eb821e3e821f1c38d1b9d0f86225844d1c1501c6038802087bf200410c436d8bfe0cfe1b7800111d21ed42208f730fc508de0dc8f7683af106421a41cf9d4e18dc7094025839e00920c9c5ff18c503b62ff846903ae03b420f411182a63f92073c153066101c60888071044a3bdc2ff8193046e3cfc63180e71b5e2a7c5368e06846f089477b80e706d9064e1ef846d021e1d3c1128ef70bfe3ce411b821102523d6c6b781931d7508de11b833e87bf17fc21184c518c60f7c430436d9b5e0db470a43df853e00f2088c0710222373c087874f16662b0c5428d608223044403843dd8882076a088c767014a0ac41278ed10221)) (q (ReplayFast.packedGroup 6 0x398c720816d1b0610f4730415d8c06203412b83c7200a3fa4128822c81a3397c06a80d102ba17fc6c1812b0882107c2a7842508a63562068c0d11c9905a61358e6081a305a406a81711cc6360c72080d1061a39820b8c16902ba03540b8858f02da0c34730820704d63b740d58a2f187e348a0b8cd8b078a10146938dc10ef61e0c56d8d1282d30d2472e4161844a1c4456b415d82ba05843bd82e115763cfa0b0c0d5004217fc7308e4d02da360c0a081611bea089422087111a2e107c26284251b7a00f404e8a4282c72ebc6de40d59cbe396c0b1817101aa2fbc36341639cb6057472681630916162c06e8e5c81c714ec28d852301c1035672f8e5b02d203540718171814a05b4117802102e2113461a80eb1b0505c6052822f02e2062412d8df48313360c72082c11cc105c61588af51be9038e0b48e4c81ab396c06a816d02621b8206acdf501aa038c72640d581aa058c0d48e4c82d3396c0b8816903163cfc2268188831705b45f7837e82e339440b48f0102e106266c182bb157505c66fa816d06a602640108131042e05c4731829b16f2062c59e8e41035e360a0b8c1f104be03d45b0818b16f208a40f98b5082db0f146c141699cb6058e730844b02c304ac6c140d59cc2112c6c18e6301aa39020aecbef001103465e2816301a105160448cf909cd04ae1e28640821701241d9824e81ff10ac5a540f389720792071c2f501e6066c327830481ab0f140d781ec81a30f141b940bf878a3e8a05ec5330f6902d673080af81b636f2050c431090102363f383b481070f14283407b8c0611b42058422809f17c402784ee80a7084419b40198042042c029801900bb15ec743405b8a8640bc6e7401980a62d3c02d805300323cfc75081951ba9006600c80531d3e020c11d80711d421a6c01bc4410e0d006600c805d00b60064029808d0db6028403d8036803302bc05a8053017a3a046c4812100321a1205ec653084e084c130817715961d3c41a8715032e371205ac82500a502be02d80531cd6365c057807b1e7e381c2718ea0815f00dc73540a19bfe2d6c6fa408d9cd62d6c728405b80a62d3c02d406f884e1e3202dc05300b601bc041c1611ca101be2bd807105aa3a8202dc0530a5e016a02ec1611c81016e735855d0e0e3ce422081470a8d014e0298107000a014c745856b0ace077c72d4053800a3a2c02d805300ba058472d405d800a01bc02e8e7880df00145ad80d11cb5014e0028e8b1d32014c73c806f1cb615a47588d690f1a10bc6ef406f800a017603882d51d6d014e0028e8b00b6001406880531cb5016e1c7805b000a3acc74c86c70b1e162c75b8eb100ba39e40388e5b0212053c1c38d9a80bb00147458b5b06ce0d942af8e5b0a36069c09583d90776084c26483f907f616ec2db80e320223cec06a89ba80b700147598e8b1d321b1c2c7858b1d6e3ac42b48e5b00e2084c19b8e7880a706fc7db4037800a1c1c1c790071aea344c0ba8c3f011a0b9a01ac2af037e05b2014cd350b1e34e200ece7d0b1e3a0200bcb2b002e302a00cc21501fd001600286031a1e0072002c00503ce00146ca8615003202d46bd823d000a00742b58f6f1b1a05740fb4019800a365400e8d97005235ec1b88da30032363411d8a0706d6350401a86dd0b1e014c6cf403584121ecc1a083a3019e3672014c0051b2a08f46148c2d003a00646c683b7059608dc15682b704ea0b7c0e586e3019e00243bc8d9d0b1606d200ccf6f0039001615a801d0aca34341628035000a0064014801d0aca02fc0b0855f00b617ec02e845f1ef2281c1df836b04ba00dc2c680ed1a6610740c4406185360a0202ece050106092c0fa405b9c2e35c475e83cb140d00a600c8005006a0b1400e8ea11c0e3a1c1d480bf1d3e3a6c11d81d6803300742b28d0d006a0b140a282a7003a001405f801900520d74746404f815e16e2014c04f006900661628035009e3a4a002c035058a00741a980610032180c0b481cf1f96385c5c38e071b5e01bc0b88fe10009006603080290032384a014c0a100c200d416283530052016c02e85fb07520c34524841f00de381470884ab084a09b40b880bd102207cc309405d80ba3852014c035035e028403082c5003a00a40f7826a8143018401a82c5003a3b047498e17075200a47614061803a15946868035003a3dbc03080a103b23a3c2c781c91d2211a42fd830d083e3a3421280571ac1076605083630069028600e8f6f058a0cb47494061853e3a1a01ac2c5003a3dbc0b08d291d0200d46ff846b08be40fc7bc8d5d00c201240ec827b00a60e9473d81470d0627e442a84f30141076600e8f6f03b100d600e85651a1a00747b782c51d021594734855f0bf639fc01a802083b3076473e42c5803a0ace2b28b32854f3a441b18ec284cb3afc0ec8ec284bb358474682d907463f0a125ce170b1a38420fac28b1b5d075e2c6828b1ba9013e00e804f0aba043c162875b041e0f42027c55f009e0e2c01040ed9ae216346b540558b1a3a6a01bc279044500a611d8bc51da2081c0678628803b0ad400e402597c60b6c359401d803a00a402a8d83004a05147304025804a00dc7208169079237d2012c1691bea075c07681690049075e1bd802080ab007430181d71b2e01546d18f391b3a1b7410c88010e01079e0a28da080ab075c014801d0c06) (ReplayFast.packedGroup 6 0x20c0868603000a3aac74b816f06ba3a92077c60304ae09441ba81bd078d03467a180d0810703bc041803881df017401c800501de096475440ef9e861854068c2bd01f1020e00281f2807303bc6cd805d01de00e404181d51d69020e07780d10106069c3c54083807203bc02e82591d6900e6077805d0072020c0fa8e0e8107020c0688451007203bc0df81db0c820efc595408380ba043401cc0d100ba00e407780fb0106069c7078eb304ae0f141938d131a61020e02e80ef01a2185404140fb81de03ec068404d88a20132068c05d01de03440d48eb481a303cc30a80ef007201740eb8ea3037e31a45298253037618bc0af874f0456034408c40f3824a0172077c13d01de01740a18da301e635ec0d48da100ba07d401a81c881e704f407781431b4603cc010414381de01740a182591b41050e30a8142827b00e402e80ef027a36646bd82570296053c0bb87d31aed04f6077803900ba36640d48da1089e04946d18149037e04f46348a530042053c12981bb2012057c3ee822b1dfe0a941bc4149806a06246bb4125835204340ba40ef82d20494077803900ba050c76181491c2a07d41c98ebe82933b0c1a98079089a11e421b8ebf1796008410b8c10828701740868148824b03bc01c805d028607542bd8ea881df185402e812506a6053408681f508f203ba0a6c1250c2a0524010844b1006072a0a4c05d0c020294158820b0832083c0db828281df03bc0104125807201740a181bf03ea00840f38e0d03ea04340df8615067a05240a681bb14a6053c129815f04560a940c6818f024a1d441d68aca83cf113c5c682a2828700e402e857b03e60cd40a141b583ce3aaa026c05d036a029201cc0391d3200e46cb8169009907261618020809b013401c81c90166061474f41ef9d3a10dc75041c980ba043402e82b115ea0f840958e9c81f700043e085291d65020e1588af51c1e3acc07d8eb48073020c0e4805d021a076c01c816e83b7000475b81db1d61072604181c900ba01940eb41c98392020e02e81a9009a017404181bf0ef61d3c6318c69027a080c0a7837881df112c0df8bcb030a190425c83bf1c2e40940758c1301dd020e0f7805d010609920f7c04d0ac60232077c9cf1565013602680ef1b3105a60d4805c810718040b7808281df013415a8d96809b0134751816900ba0754026816901de01740f781f584ae31a20f7c2451d520cbc706404d82d203bc02e81d5037e04f4634804d004208bc0dd85df0afa0ad41b384410546381a0b4c16903de3a8a0f9ceab03ce00220f7c16901de3aac29b81e78b1e3a9a0b4c0ef02d23a64750850b1d39075e0d3800880d3095c03440ef80ba03bc086cf43037e0ac409e831d07dd03be077805d1d32043470382591d3e029422781b587d200820bac3350105050e0da800881df0174300816f0352020e30082b1014a3bec129889305a630ba02ec00b1c9a017400580a318d208bc3bd878302c5016e731858d1cb9014e10a85748017002c0f38d94806b368c2c78d9e8017014c00580ef00b600d40f380530a9e07943fc405b83ce07bc74340358106079c02e81ef001600847458e8700021f9c3bd874f027a06fc0a78125031e063401a805a8107079c02e800b0042344c117824f1e8e1e1c3e081750286020a0bace8f1d1602fc74840ef9e7205d468981d70c560c2a029c0531d1a014c02e877b0e9e1394747813d029e03ba0e4c1c900110236000808c83df03640054119827a3ac425f8d6880a7017408c80531bc60a3c6f041e59d1e163c749408d8f8202320ecc3070fc5072e0958ec081f7114409540f583b235b2043cd6f1e7e35c2041ce8b010e3812005c02101f6017419c80f50016020c3bd8d2b1d1e3a1c1b68e93067e0b6401c8e8c81071e1c3e081e51a55002e07a833900ba1dec695800b1d1e158c6318b3300723a4c16c8e8c801701743bd874f06a617041e28083013208a41b58dcf04363f940a7800b061e2ce451340f58672017407a8d2b1d161e1c3f381ef0396112c2268e911d1e203c70241ef8f0e1f040f2c1ef1d0d03d619c8e8b00ba0ce469580f506fa3a3c4078f010a7e079470240f58f0e1f043bd83c5017e0e747488e0501ea158c10481ab1e7e042c0ec41ef878a28ba08cc13d18d206fc0a7822f0ef60462034c14d03c2155405d853b093601a20f3c1e700b907b60958ebe83cf1dec20b40cb8e5a3bdc06541df83fa008207dc3391b29032e790829b097240245ff80fb019507662c78d7083af05d40568d12839f01241e74169800a158c6378cb705d23bba02ec1691d1205a415a800500ba3a2a0e5c40f084e3a1a0b4c3391caa36f415a80051cb605a47284033874600ca0e4ceb30b163ac20daca311d4d069e75b858f1d65068e2a5864d072a14320cac5450a9610e20c5c0010cf50626214865482db028c0b68171800a39520b6c0d502da0c7c72882d11cb505b615a80d482d309e45b7415d804206546de40d581463952053c317064617dc16981c504b2029a051c0a31cbd034615281a2814703440ae80210146360c0b88e410cd21052051c0d501a20574051822f04ae093c6c18bc71c8105760ae8e6302da360c72081691bea19a40104169835e0354068807b02d105c60b682b104b22bd40b8415d81a206a40ae816d02e3398443b8df482bb034406a807b02ba))) (q (q (ReplayFast.packedGroup 6 0x3f8c6f38d39147615ec755405f9bbe1d1c004839f09de069a01ec1a1052d00e60b5804b007a00e402581a10ad219cc0f18cff0442053c06c82ab16ce06ac209813e807302cc01c405d82722d9a01ec16b00423a640b581a1042e15a4263867303c6013407b8cff01460ec41108c890176053c31d834f038603642f385f10a76125415581a70d6600f40808eb313fe0d2c1f38ea2807300e46ea404b809605ac0ed8021084e04c43c6818b1d79012e025805f02d6035a025c05d0096017e02a8008809715ac02581e3174e33fc0a7822102f208ac02f82ab0319023e16383d2809706740cf8133045605ac026856b01f6049404d8bcd011e053c09d804b00bf06ac069862900f9012e115808f009608ac02f82fb07aa034204dc19f026603842b58133017606740cf822b02d60134092809b0276318c0ff805e827306ac1f5405f85563424080805f06061a7c0048069049601ac36e844d048227bc31940e181a6012a04dc19d033e08ac155856b0336095404d80968177411c05d81b306a1026e8018541069d01760b58e9900ba05ac02680e080bb04f4099809b179a2e9c0bc819f04560aac0a7862900b903ee2a583910c75026e110816b0ad6049409e8133027203ec0a181e302f208ac1558255031a3eb417e8f990135050e11081330ad606743df822b055609540a1820c81f703dc0b580fa828736cc67587e1069904f6099856b02d6318c6848125027a2f345d38179033e08ac04780fa827b0d4c0b58139044207fc10080d3031a1efc6d985f507aa034444380fb0c7a026c801858681f7134c03586dd04960e6c07d413b877a11d423b413589720082099c565043e05f409a404d8ad601341c288a71da618ec05c84f11e0a3ea41dc8d0707750386757835d1d59005e60580170602147429d80e0826335a46b88d4d097200e2092c0b916620d42064c5690191047e6b58d710d06163458e8218821b04341124119831a06ac08c40c9845606940e34081844a23a4388844100ef033464e84e7084a12ac03b80810191046e2178a2c823306e476540ff8b1a0f7c07f40ab862602aa086c7111e19042e0848137029e083c074405580aa3a8207ec58d1d6d03ee71e858d1c7503e615585e881e73a342c68e9281d3093c1128ed11dee03a2077c4270315030e35880c281d304fc20d81f88187030c33f40df849e3b4413e40d9834a04ca068c0d30bc902be07e8302814715ac08d409d8ace342204acb2b0a422a2a035cec30b1a3aea034cea50b1a3aaa02ec0df04090166244806a809b0014174400b8242002a020c21b032d00466c1804d0022396a01fc429031500460088e55056a15ec728403990be1f9c5604011809a396c01c805d0022394421380411c9a00fc79840419ca2109c64d8653014617040208e61089608ec4fa8c7b1fb62d8c3ef83c31da220ec7c18ecb0c4a06b402c40419ca2109c79f803f954a1e346ac401180d20174008823f1c99004602e82251dee028c0578dbd02c6398410a822f0a6a3cfa007c0cd044a0854199400d888208bc12386f104663cac024800d06aa0044007813b013a025401f400d845e091c37880490216010409d80e919e2003202ece6300d2057402e4069809a396a02ec05d00b61e2a02ec04d00ba01a472d8e511cc6109c05ac18b004101a62b38d091c99017602680b51cb501360028e55009a009402e80d11c8201a42698f0100b501a6720819300d23982068c025009a159c80c805d1c82398411d834702c5017602688f91c990136728804d1cba35641d187471b7901362a7805d00b6013202ec05d0bf6157c2c98aa480bb398401c805d087e398a02ec05d1c99026611d8451061101a6731823b1cba0a24010405d8c06013479c805a809b1b1c72840399c82009601c805d004a06a40344025804a001406a805d03aa013201cc02500ba00e40b480991b0a00140688d80813300e40128e5b013200940b8409982d200e4012805d014602640268e528133009405181690072017404c80d103ea37da068c04d0145026601280a302d20174026802502d200e473284511c3a23a4151836f045e344c692403980ba06a40128e61081200e4012805d013207d46fa4099804a03cc098832e80d300946c180251cb60094730809900ba158c79880d9056a00940348b951bda200c6fd4099807201742b18f31056a009403c811f08f20084098821701d62f2c5754083989218ea01cc16d004b05a401c802500ba020c026838281070434068404d821a020a012c05d004a075402e8039004a0134041c3e50c0600140df809902ca020c64e4099800a139c25381448107154c07c404d80ba0434012c05d0352017401c8025009a0f94709404d80ba00e404180251fda03440268bbd088218e43db8eff01dd01365c3878a804b00e402e83250072001404c804d010601747f6802101a207b42208c9d09ce12ac01280eb059a0a4c1ab8fb51d863afc1e28ae90cb22b9a026c08300ba00e4301804d00421144151812b067e08bc6898d34809b020c228804d03de00e402e804d004a001407d80990106180c7f6802101d605bc2528eb91d7a1a84574404d809a020a07dc03901f6164c3148a6f010503ee2c9824300b903e627484cd0a2e1342041c05d0072020c086800501f23aac301800501f63ce475240fb8b1a1fe207cc05d0072) (ReplayFast.packedGroup 6 0x3b040d7801905962e1a00cc0110036009400e8de7042200d400f81f1003206d476083c5035e18a428388f1076e0dac0a78ec30ac20c3401e80231d4100f6108801b003e07c400c81b51d820f140d78629049e0a1c37d830d0086069c6b8802b0cc500a654d8de0803f00a400dc01f00d6006c037817b065200f40e68bcc807b001c0bd81091cd6051c3a38dc4803f01ac00d800700ea007c6948007007a363404180d300fa0084358805f003239cc73480c301e217fc73f85e50bbe39e41df83f904d205041ea822f015e37fa041c19f052d01f611580d303a5007e00d807500d6001c00f8d29034215a45b3895f038e04dc0e282f7014a089a03ac01b05520054158806f044e04ba037c01b00d6001c694406b9ede006a00ac2a90029018e0058e40809f00946e2404b9cf639a46e2821100730bb46ae401b8036009469480711a45006e012801b0072018c06a85611e6201c40054039809e007e55b8e7a8037006c01c8c630ac6337458d83990bf213c41dc83ff08021604148801e8073009400d804f1c8239ac73d8a6d1b89006e031854f01ba00e42b08f31004a012c03580b1003605fa035c093012e0be4056818104c5006e00d83ec80970044038854f00c6124473f8e791bfe018c02e8e731cd62a3c5088427009501962ff80a1083d018e032801880bb33741cc8d07093e05fa02bc007009d014e04a86b71515013e03880108067001c008400b801639a402982b500a6013c01980dd1cd63a0402b842704261a140104033809e014c0198005070a158c0d1863a8067014c73580191cf634a46c680331ab9015e0028e7880a739f4029805701ba013a02bce73069239ea029c01d02063a02027c121004a39a40908025009e37140028e7900a60082027c121004a39f473f8e731b8a013c73c904b0fbe3b7405f8d8c809f0484012804f156e39ec00e85ff02de0484012804f003a17fc6e28cad1ce632ac735821105e20a1c1908127067e074413782b90ea9013e02782b5024200940028e79003234a47358dc504461c54108842902aa01d41a1404f824200943c58e72809b011c7f082f080973f6c3ef836b077e20ec08940398be20f5c2518472802f060c2ed8046800f005c025804d000a001c01c8de11baa377c21385690342033c11c823b1b5e379444f829914ae0cac6f383f7009e2e72025c04b002d0136003804d00ae35340378dd480af001c2b5803900122a6c06f840c809b005c00280071bbd00e601c80071b9d012e002804c802f1594003804b002e377400380391baa373c2138b4900d635346ea8057081a2a6a00bc0071bba012c2048017000e018c02e8de080c700e40038dcf03ba06840608109019e0a34031822f047206341cb8daf0106078202ec0070072373c042840d1bce1b64010404b800e00e46ef8dcf00d6021c00440178aca005c0038ddd000e012c6ea8d1f06de02f4800404b800e00e46e78085081a01740354017800e01f400b8ddd000e00e46e7804b00d701ac6f0404b8b26028a00bc0071bba012c03e80070072026c6ef8dcf1bc240646bb8de5013236bc2f884ef1666092400b409b80fa001c04d407d8096001c03e8ddd03c6053c0038d4d1a3e378c1428d7680fb012c5d3803919fe089c16981e3029e0a34003818d03560d6c6f0807d07fa2a6a051cdd51a9a347c67180aa80970684003804b1bc2377404dcdd51bbe353468f80ab010f2ccc54d404b8342001c02580871bd2406406f8dea810f001c6ef80071666377402ec00715361e2a025c0391b9d001e025821501a2001c02e8087085e012c10a80e1000e0174043842f0146012c10a8d6b01fe0edc04d40a39d621e346b4404b800e017401c804b010e3a242bd8e8a8097001c02e8087009615a403581a10ad210bc01c80d71ac1012e003805d0072021c217804b014608540708d6b01fe08542b980da814735843c68e8c809700e40038e8b042a012a043c0391d0e359474c821501d101ae0d0810a80bb01ac01c805c80d701ac04380a3000e02ec2b584430856085408682250642037c46387111e4220445218ce70c26121c27f865f07e6116205dceb10ad602ec00440a380d6001c0268d66810f01ac01c8007009a3a22035c00700d600e42b580a3042a021c06c80e91d61036610a80d901d310ac070c10d0041036e21582150a66049c19088c70fce20dc11a8ce70c26112434587990cbd03662b584d30177037c1fa80fc810f00e42b580a31ad235ac04280ff010d028e7458e8d01b6134c748858d16ea157a035c0390175001e15980a3004201ac00380d9042a0434190842f05363a8206cc2151aca35c4217829b08420b3c0704007842a001c02a816101d9001e10a828b044608e411d87150f0a036456b80071d4101ae051821501a215ac10a806a81c31a0421a834481b3047c6a8831b1add01ae00483b7203201aa068c109029e03a2051c0a3007203442b481a11ac23a1c21780d780420434107813681a3028c01c8e8d1ac23a1c1d1874681770684084828d02ae0632051c56b166600e4051805d83420424146814f00b9028e01c80f30541026e2b28086807300e415886011e620294105822f025a046202fc60100be0ac4798820b043e04b41ed405f84424122025c0211d62377c08d8d688073012c01e81a102d600e402f8021084e091c1128ef31e42)) (q (ReplayFast.packedGroup 6 0xdbc01981530036172c1e782ff00563502000c001003e003402b830d0042000c6f38de500c200f46e74003801a0064003801102a6000400182471dfe299c00980171d0d004e0068019000e00440a982471dfe299c0008005003e004c0228e88801b0004002801d000600647358dc5006239ca000c01d0002015c013801d000607ec73580230af639ca000c001003a003473c401d803a00a400f400d8002001c72d801901ce377a000c0030032008401780070022054c00080670a5a3752000c02f0032001c0088153001a00042148ddd003635da000c00d0032000446387b50fc60912017c01d003e00bc014c02500da31a401a81230b69003600e801f005200bc00681f5101e18142af402f800600847358e81007e3712014c021000600a46ea80411bcd00a600c80070022054c00180210af6019c29640279cf2001c0388e5a8047076400c401d8052008c00e8027005e018a013c0290046009c00e8dc50042007c2b4800f1e6239a2007c42f001e3572018c36f085e178a014c019000e05b403881530052163c1988de68053001c0b6801902a60cc46f14027800639aa006c5690049000e01b801f00520ec41d78003001a0ad42b38ddd1bbe3cfc0468de4801b19ac22e8064800700dc5d480310032001c01080371b7a054c00f82b50ace000c1868d09044a060c0238f2105c609dc24683112012003442740038062006400380371b7a054c00182ff008e00ec0c7822f063207040c682f3004e3c5a01ec045003d00ee00c80071b7a054c00f810f0eb604fc0d58052806f006401b80308073006401bc007021e1d3c08880108063008c014839f1aba37140108019019a091c37b80310092363201ac1bf16cd00be1f780a5014e09341164029803e159c1a8801f005200bc01a801d0152009201ac02f1e26007a017c02f003e13bc0c38ad8805f00a4212802f004a390400583ef014a1804158819b041e09fc3408267043900be1f8801e8053007c5a085670abe00a420181950bfe3c22014c01f16820dac2b3855f000e0064014802f0bfe3c4c06a815301ea073c01a402f800e007c00c8f6309e616fc2db818f0be20bfc06a40298052007c0038567000a0da405c82710b7e063c00882ff003100a600f8b41093a159c00c800307ee038c18a843309e616dc014835f022a045c0824029803e17c40474027853a024200fc01f1ede009c6ae8021003200a402480271cf6091c37b802f0b3600da017c2470dee0124045802e806f022c0184029804e36347b7801f804a009c0148025004e39ec720801f07de083c01c402980963902013c057003f00640148023003e001c073805a803f3a042c68e7a80370dbc15f83cf007623c200cc01b0032008c013858d1d02001c008801f1a7200a453680550ef60eac13940278032009c758801b00523af40218020804f00640118e7b000e004400d8029004e180c0108c6300aa086c217838d023d009e00c801b01e6009c0118e811d7a001c008802904220bb4076402780360064011858d1cf6001c00881df0051007e00d801900d20014011801f0b1a34cc73d8eb1000e004401380550ade00a2013c01b003216340028eb1005210a405a401f8036006403480051d6e3af415a80551ae20e8c331802880330064013803d0042006c69c801f1a560a6c0308225064234dc01b83cd0e1100de69c80cb061a34c200fc0191a3200f400880211e72006c69c86031a6212e40cc8d1e803300f400c8021002200dc028801f1ac20c3402e83e31d0d007e00f803d00420b540084051803e00dc01e80210022043c3c1801b00a2358474585430332373a028c29b167500de022801f007a00640108011006e35a402c838d008100de028803d003e008400884b900be03bc01b405f8ace041c6ee81991acd00de25c8e97006e00b2028c03d0032007c010805100b212e400081850fce2b046ea809d1bc9016674c85671a120172028c03d0022007c01080010fce01045e0838d1ad101060778dde803f010401e80210022006c0288eb70362091c41a870d003e379a028c01b007a006400880211ae217042c9859100a2011474940519a023414087874f0f06084c61e8b3b025208c411a829503220d62020c02300363a0401e8011004601040118d5d004200f4008801b1b8a011473c80e5033101163018f38808339a40ef8dc4807b008c00d8007034215a42da801d19fe083c01e8b6701a608840208021023a39a2020c02300363a0201ec007004e16d41648569034233fc06482ab0526083c01183211cd1009e69480239ede009200fc74f085609cc0204019803600640f28025003a00d4314801f0046163c0d7824f03d20e1c37d822f029e15840138b87007a06d41e2812b03d6011201ec707071e401c23783dc804f0b5c6848ec28047008c00d8025003a00d40138b870042006c314805f034e001401e81b4804f33cc67b80110046006c00c81e50c52164c012801d006a007c03c802100be091c1278233034e1bdc3868edd0e560014301807b036a013475f8d6d02a2020406680770ac20dac22084670c820f0c1e080271d3a1114028842500b2022401884ab19dd014606682470e1a153403983a100a1009e0608027074e2d0202fc01b1d82010e215818a807b0e6c1868ebe8047006c5d44019802200640ef8b9c8033009400d801d006a) (q (ReplayFast.packedGroup 4 0x31c07586650189003e00280070006007c6e2800d82ce003403680f8800b000c0278003000200640128dff1c82003c73980051cf210ac172400f800600046ff8007003e0064022887b1cf1002e00580250016001c00f816705620032005c001000637fc00c8dc5013e001c6ae802107de0894066820f0995001e00c80070016000c00f8e41034239a40008dff049e091c379870d001e0044735400f800600840078dc4802302dc6e2400b803e00940d08569026e33fc006829300150036036803516ce257c292400b841e00940368123002a31a419081e4800f000c003800b0b8200640908025003e164c6558cad1cd208440ef840705e2049c143859105ba0ae40ac815b06b1001e09080251b8a000e0008019007200cc0a98daf000605cc6e740038072000c01980011b5e007c2b3801902a6342411b8de4800700e40008003000e36bc00c803302a605cc010862f046e011c17f82250eb6063c396813f035606341498011001a2aa4016401180223a240028e8a802300cc00c8183041e054c023822f002e13d475a400d80420064019815300e204d429f8ec316ea0132003c003003200cc0a9807100023a5c70380051aca365c74c80b3008e1564024807e8007006401981530002000c70381730042365c743839b009a17f474f40038032) (ReplayFast.packedGroup 1 0x12003c00f80050016001c0018001004200346ff8e811aba08940668d8d0e5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32413 : (runProg 6 (evenMask 217) (s32413,get4 s32413 0) p32413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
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
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h85 h115 h116 h117 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s32413 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3761,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨Z1287,Z4903,Z1287,Z1287⟩,⟨(R u112 Z2071 112),(R (R (R Z6070 u37 37) u70 70) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2937 113),Z7325,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z531,Z3983,Z531,Z531⟩,⟨(R u96 Z1444 96),Z5141,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R Z6316 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R (R Z7611 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4251,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1608 96),Z5418,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R (R Z6625 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3392⟩,⟨⟨(R u116 Z1035 116),Z4673,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1845,Z5738,Z1845,Z1845⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7086 u71 71),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3824,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1338,Z4959,Z1338,Z1338⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6128 u71 71),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7409 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z574,Z4043,Z574,Z574⟩,⟨Z1489,Z5186,Z1489,Z1489⟩,⟨(R u112 Z2281 112),Z6376,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,(R (R Z7747 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z883,Z4397,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5460,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨(R u85 Z1128 85),Z4729,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1942,Z5833,Z1942,Z1942⟩,⟨Z2750,(R (R (R Z7150 u37 37) u71 71) u101 101),Z2750,Z2750⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3856,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1380,Z5062,Z1380,Z1380⟩,⟨Z2189,(R (R Z6174 u74 74) u77 77),Z2189,Z2189⟩,⟨(R Z3050 u115 115),(R (R Z7493 u37 37) u101 101),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z628,Z4111,Z628,Z628⟩,⟨(R u32 Z1531 32),Z5242,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u37 37),Z6526,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7814 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4471,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5586,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2476 112),(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3464⟩,⟨⟨(R u85 Z1189 85),Z4763,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1984,(R Z5879 u70 70),Z1984,Z1984⟩,⟨Z2787,(R Z7214 u74 74),Z2787,Z2787⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3876,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨Z2225,Z6242,Z2225,Z2225⟩,⟨Z3120,(R (R Z7544 u37 37) u101 101),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z4185,(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1575 32),Z5280,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6576,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3326⟩,⟨⟨(R Z1014 u52 52),Z4609,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5682,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R (R Z6984 u37 37) u70 70) u101 101),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3510⟩,⟨⟨(R u96 Z1235 96),Z4805,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z6012,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7267 u37 37) u74 74) u101 101),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨Z160,Z3765,Z160,Z160⟩,⟨(R (R Z1304 u73 73) u81 81),Z4916,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2083,(R Z6094 u70 70),Z2083,Z2083⟩,⟨(R u58 Z2959 58),Z7355,(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z544,Z3995,Z544,Z544⟩,⟨(R u96 Z1451 96),Z5145,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u58 Z3175 58),(R (R Z7697 u37 37) u101 101),(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨Z777,Z4309,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5433,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6636,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3397⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4691,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u116 Z1850 116),Z5746,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7093 u71 71),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3572⟩⟩,⟨⟨⟨Z262,Z3829,Z262,Z262⟩,⟨(R (R Z1357 u74 74) u122 122),Z4984,(R (R Z1357 u74 74) u122 122),(R (R Z1357 u74 74) u122 122)⟩,⟨Z2145,(R (R (R Z6137 u37 37) u71 71) u101 101),Z2145,Z2145⟩,⟨Z3028,(R Z7422 u77 77),Z3028,Z3028⟩⟩,⟨⟨Z586,Z4051,Z586,Z586⟩,⟨(R u85 Z1501 85),Z5203,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2292,Z6414,Z2292,Z2292⟩,⟨Z3234,(R (R Z7774 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4417,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1652 96),Z5470,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R (R Z6810 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3443⟩,⟨⟨(R Z1147 u70 70),Z4735,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1946 u37 37),Z5848,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2773,(R Z7157 u71 71),Z2773,Z2773⟩,Z3619⟩⟩,⟨⟨⟨Z354,Z3860,Z354,Z354⟩,⟨Z1386,Z5066,Z1386,Z1386⟩,⟨Z2200,(R Z6190 u74 74),Z2200,Z2200⟩,⟨(R u58 Z3056 58),Z7500,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4123,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5258,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z6537 u37 37) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4503,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1759 u97 97),Z5601,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z6906 u70 70) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3489⟩,⟨⟨(R u32 Z1203 32),Z4771,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1998 u37 37),(R Z5956 u70 70),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2797,(R Z7222 u74 74),Z2797,Z2797⟩,Z3660⟩⟩,⟨⟨⟨Z471,Z3880,Z471,Z471⟩,⟨Z1411,Z5106,Z1411,Z1411⟩,⟨Z2229,(R (R Z6264 u37 37) u101 101),Z2229,Z2229⟩,⟨(R Z3131 u57 57),(R (R Z7580 u37 37) u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z724,Z4209,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5291,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),Z6596,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3333⟩,⟨⟨Z1018,Z4621,Z1018,Z1018⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5700,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2555 113),(R (R (R Z7009 u37 37) u70 70) u101 101),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3527⟩,⟨⟨(R u96 Z1242 96),Z4810,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),(R (R Z6030 u70 70) u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2861 u52 52),(R Z7273 u74 74),(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3773,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1315,Z4926,Z1315,Z1315⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6104 u71 71) u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R (R Z7372 u37 37) u101 101),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4015,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z6358,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3194,(R (R Z7710 u37 37) u101 101),Z3194,Z3194⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4349,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1638 32),Z5437,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),Z6684,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3417⟩,⟨⟨Z1107,Z4705,Z1107,Z1107⟩,⟨(R u116 Z1856 116),Z5813,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2705 u21 21) u37 37),(R Z7103 u71 71),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3842,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1362,Z5030,Z1362,Z1362⟩,⟨Z2164,(R Z6142 u71 71),Z2164,Z2164⟩,⟨Z3035,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z600,Z4079,Z600,Z600⟩,⟨(R u85 Z1510 85),Z5224,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2305,Z6422,Z2305,Z2305⟩,⟨Z3252,(R (R Z7798 u37 37) u101 101),Z3252,Z3252⟩⟩,⟨⟨(R Z931 u81 81),Z4439,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),Z5508,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R (R Z6856 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3452⟩,⟨⟨(R Z1169 u21 21),Z4750,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1967,Z5859,Z1967,Z1967⟩,⟨Z2777,(R Z7181 u74 74),Z2777,Z2777⟩,Z3637⟩⟩,⟨⟨⟨Z365,Z3864,Z365,Z365⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2209,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2209,Z2209⟩,⟨(R Z3101 u122 122),(R (R Z7523 u37 37) u101 101),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z678,Z4147,Z678,Z678⟩,⟨(R u96 Z1557 96),Z5262,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6542,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3318⟩,⟨⟨Z991,Z4533,Z991,Z991⟩,⟨(R (R Z1763 u66 66) u97 97),Z5627,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R (R (R Z6924 u37 37) u70 70) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3496⟩,⟨⟨(R u32 Z1212 32),Z4779,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2020,Z5966,Z2020,Z2020⟩,⟨(R Z2812 u51 51),(R Z7241 u74 74),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3884,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5120,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z6290,Z2235,Z2235⟩,⟨Z3138,Z7596,Z3138,Z3138⟩⟩,⟨⟨Z738,Z4229,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5305,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R (R Z6612 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3351⟩,⟨⟨Z1023,Z4635,Z1023,Z1023⟩,⟨Z1825,Z5706,Z1825,Z1825⟩,⟨(R u116 Z2667 116),(R (R (R Z7015 u37 37) u70 70) u101 101),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3534⟩,⟨⟨Z1254,Z4848,Z1254,Z1254⟩,⟨(R u48 Z2048 48),(R (R Z6042 u70 70) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2867 116),Z7307,(R u116 Z2867 116),(R u116 Z2867 116)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨Z186,Z3813,Z186,Z186⟩,⟨(R u58 Z1325 58),Z4939,(R u58 Z1325 58),(R u58 Z1325 58)⟩,⟨Z2115,(R Z6118 u71 71),Z2115,Z2115⟩,⟨Z3006,(R Z7398 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R Z563 u67 67),Z4023,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1482,Z5178,Z1482,Z1482⟩,⟨(R u112 Z2274 112),Z6368,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u122 122),(R (R Z7741 u37 37) u101 101),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4365,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5442,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6723 u37 37) u70 70) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3424⟩,⟨⟨(R Z1119 u21 21),Z4719,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u116 Z1860 116),Z5825,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2743,(R (R (R Z7137 u37 37) u71 71) u101 101),Z2743,Z2743⟩,Z3595⟩⟩,⟨⟨⟨Z309,Z3850,Z309,Z309⟩,⟨Z1374,Z5058,Z1374,Z1374⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6164 u71 71),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3044,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3044,Z3044⟩⟩,⟨⟨Z616,Z4095,Z616,Z616⟩,⟨(R u32 Z1521 32),Z5236,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6500,Z2314,Z2314⟩,⟨Z3261,(R (R Z7808 u37 37) u101 101),Z3261,Z3261⟩⟩,⟨⟨Z936,Z4459,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5541,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2472 112),(R (R Z6862 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3458⟩,⟨⟨(R u85 Z1178 85),Z4755,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5870,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R Z2782 u117 117),(R Z7205 u74 74),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3644⟩⟩,⟨⟨⟨Z377,Z3870,Z377,Z377⟩,⟨Z1401,Z5077,Z1401,Z1401⟩,⟨Z2214,(R Z6230 u74 74),Z2214,Z2214⟩,⟨Z3109,Z7537,Z3109,Z3109⟩⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,⟨(R u96 Z1561 96),Z5266,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R Z6570 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3322⟩,⟨⟨Z1001,Z4583,Z1001,Z1001⟩,⟨(R (R Z1788 u3 3) u51 51),Z5661,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2501 49),(R (R (R Z6951 u37 37) u70 70) u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3503⟩,⟨⟨(R u32 Z1219 32),Z4799,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5994,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2823,(R Z7255 u74 74),Z2823,Z2823⟩,Z3684⟩⟩,⟨⟨⟨Z512,Z3975,Z512,Z512⟩,⟨(R u32 Z1430 32),Z5137,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2239,(R Z6298 u77 77),Z2239,Z2239⟩,⟨(R Z3153 u117 117),(R (R Z7605 u37 37) u101 101),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z748,Z4241,Z748,Z748⟩,⟨(R u96 Z1604 96),Z5345,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R (R Z6616 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3375⟩,⟨⟨(R u116 Z1028 116),Z4649,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1839 u52 52),Z5727,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2671 116),(R Z7054 u71 71),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3540⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z4874,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),(R Z6058 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),Z7316,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1293,Z4904,Z1293,Z1293⟩,⟨(R u112 Z2073 112),(R Z6074 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2939 113),Z7330,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3987,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5142,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u58 Z3163 58),Z7616,(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨(R Z773 u77 77),Z4263,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1624,Z5422,Z1624,Z1624⟩,⟨(R u48 Z2404 48),(R (R Z6626 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3393⟩,⟨⟨Z1036,Z4683,Z1036,Z1036⟩,⟨Z1846,Z5743,Z1846,Z1846⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R (R Z7087 u37 37) u71 71) u101 101),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3826,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1354 u74 74),Z4971,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6130 u71 71),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7410 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,⟨(R Z1490 u21 21),Z5189,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2285 112),Z6396,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3223,(R (R Z7769 u37 37) u101 101),Z3223,Z3223⟩⟩,⟨⟨Z894,Z4401,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5467,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R (R Z6798 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨(R u85 Z1130 85),Z4731,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1943,Z5834,Z1943,Z1943⟩,⟨Z2754,(R (R (R Z7151 u37 37) u71 71) u101 101),Z2754,Z2754⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3857,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1381,Z5063,Z1381,Z1381⟩,⟨Z2192,(R (R Z6175 u74 74) u77 77),Z2192,Z2192⟩,⟨(R Z3051 u115 115),Z7496,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z634,Z4115,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5247,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z6528,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7817 u37 37) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4487,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5591,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),(R (R (R Z6902 u70 70) u74 74) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3465⟩,⟨⟨Z1192,Z4767,Z1192,Z1192⟩,⟨Z1995,(R Z5883 u71 71),Z1995,Z1995⟩,⟨Z2789,(R Z7217 u74 74),Z2789,Z2789⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3877,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1408,Z5100,Z1408,Z1408⟩,⟨Z2226,Z6252,Z2226,Z2226⟩,⟨Z3121,(R (R Z7545 u37 37) u101 101),Z3121,Z3121⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4197,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1576 32),Z5286,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6582,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3327⟩,⟨⟨(R Z1015 u52 52),Z4613,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5684,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6985 u70 70),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3512⟩,⟨⟨(R u96 Z1236 96),Z4807,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6014,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2837 u117 117),(R (R (R Z7268 u37 37) u74 74) u101 101),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨(R (R Z1305 u73 73) u81 81),Z4921,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2084,(R Z6098 u70 70),Z2084,Z2084⟩,⟨(R u58 Z2962 58),Z7360,(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z545,Z3999,Z545,Z545⟩,⟨(R u96 Z1452 96),Z5146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6322 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u58 Z3176 58),(R (R Z7705 u37 37) u101 101),(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4319,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1632 32),Z5434,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z6646,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3399⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4693,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1851,Z5749,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R Z7094 u71 71),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3574⟩⟩,⟨⟨⟨Z263,Z3830,Z263,Z263⟩,⟨(R (R Z1358 u74 74) u122 122),Z4985,(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,⟨(R u58 Z2146 58),(R (R (R Z6138 u37 37) u71 71) u101 101),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3029,(R (R (R Z7436 u37 37) u77 77) u101 101),Z3029,Z3029⟩⟩,⟨⟨Z588,Z4053,Z588,Z588⟩,⟨(R u85 Z1503 85),Z5209,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2295,(R (R Z6417 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3235,(R (R Z7775 u37 37) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z920,Z4423,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5480,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R (R Z6831 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3445⟩,⟨⟨Z1148,Z4740,Z1148,Z1148⟩,⟨(R Z1948 u37 37),Z5849,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2774,(R Z7174 u74 74),Z2774,Z2774⟩,Z3620⟩⟩,⟨⟨⟨Z356,Z3861,Z356,Z356⟩,⟨Z1388,Z5067,Z1388,Z1388⟩,⟨Z2203,(R Z6194 u74 74),Z2203,Z2203⟩,⟨(R Z3077 u52 52),Z7513,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4135,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5259,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2344 u77 77),(R (R Z6538 u37 37) u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4507,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5603,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z6907 u70 70) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3491⟩,⟨⟨(R u32 Z1206 32),Z4773,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1999 u37 37),(R Z5958 u71 71),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2801,(R Z7226 u74 74),Z2801,Z2801⟩,Z3671⟩⟩,⟨⟨⟨Z472,Z3881,Z472,Z472⟩,⟨Z1412,Z5107,Z1412,Z1412⟩,⟨Z2230,Z6268,Z2230,Z2230⟩,⟨Z3132,(R (R Z7589 u37 37) u101 101),Z3132,Z3132⟩⟩,⟨⟨Z735,Z4211,Z735,Z735⟩,⟨(R u32 Z1581 32),Z5298,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z6600,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3335⟩,⟨⟨(R u116 Z1019 116),Z4625,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R (R Z7011 u37 37) u70 70) u101 101),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3528⟩,⟨⟨(R u96 Z1244 96),Z4817,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R (R Z6034 u70 70) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2864,(R Z7285 u74 74),Z2864,Z2864⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3774,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u58 Z1316 58),Z4929,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6106 u71 71),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R (R Z7373 u37 37) u101 101),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4017,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1466,Z5164,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z6360,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3204,(R (R Z7711 u37 37) u101 101),Z3204,Z3204⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4353,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1640 32),Z5438,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2428 112),Z6686,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3418⟩,⟨⟨Z1114,Z4713,Z1114,Z1114⟩,⟨Z1857,Z5815,Z1857,Z1857⟩,⟨Z2734,(R Z7106 u71 71),Z2734,Z2734⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3847,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1369,Z5053,Z1369,Z1369⟩,⟨Z2167,(R Z6150 u71 71),Z2167,Z2167⟩,⟨Z3037,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3037,Z3037⟩⟩,⟨⟨(R Z612 u74 74),Z4083,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1515 u77 77),Z5229,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2307,Z6442,Z2307,Z2307⟩,⟨Z3258,(R (R Z7799 u37 37) u101 101),Z3258,Z3258⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4449,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5531,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),(R (R Z6858 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3454⟩,⟨⟨(R Z1170 u21 21),Z4751,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z1971 u101 101),Z5865,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2778,(R (R Z7188 u74 74) u77 77),Z2778,Z2778⟩,Z3639⟩⟩,⟨⟨⟨Z372,Z3866,Z372,Z372⟩,⟨Z1397,Z5071,Z1397,Z1397⟩,⟨Z2210,(R (R (R Z6204 u37 37) u74 74) u101 101),Z2210,Z2210⟩,⟨Z3105,Z7524,Z3105,Z3105⟩⟩,⟨⟨Z679,Z4153,Z679,Z679⟩,⟨(R u96 Z1558 96),Z5263,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,Z3319⟩,⟨⟨Z992,Z4535,Z992,Z992⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3498⟩,⟨⟨(R u32 Z1215 32),Z4788,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u101 101),(R Z5970 u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2813 u51 51),(R Z7247 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3885,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5122,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z6292,Z2236,Z2236⟩,⟨Z3144,(R (R Z7597 u37 37) u101 101),Z3144,Z3144⟩⟩,⟨⟨Z739,Z4233,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5306,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R (R Z6613 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3352⟩,⟨⟨(R u116 Z1024 116),Z4643,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1827,Z5707,Z1827,Z1827⟩,⟨(R u116 Z2668 116),(R (R Z7039 u71 71) u74 74),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3536⟩,⟨⟨Z1255,Z4854,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z6046 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2869,Z7311,Z2869,Z2869⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨Z187,Z3820,Z187,Z187⟩,⟨(R u58 Z1327 58),Z4941,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R Z2130 u97 97),(R Z6119 u71 71),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3009,(R (R (R Z7403 u37 37) u77 77) u101 101),Z3009,Z3009⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4029,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1485,Z5183,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R (R Z6369 u37 37) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,(R (R Z7743 u37 37) u101 101),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4367,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1645 96),Z5453,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z6724 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3427⟩,⟨⟨Z1121,Z4721,Z1121,Z1121⟩,⟨(R u116 Z1864 116),Z5827,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2744,(R (R (R Z7145 u37 37) u71 71) u101 101),Z2744,Z2744⟩,Z3596⟩⟩,⟨⟨⟨Z310,Z3852,Z310,Z310⟩,⟨Z1375,Z5059,Z1375,Z1375⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6166 u71 71),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R Z3046 u115 115),(R Z7469 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z4101,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z5239,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2316 u37 37),(R (R Z6502 u37 37) u101 101),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3262,(R (R Z7810 u37 37) u101 101),Z3262,Z3262⟩⟩,⟨⟨Z941,Z4461,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5560,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2473 112),Z6864,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3460⟩,⟨⟨Z1181,Z4757,Z1181,Z1181⟩,⟨(R (R Z1975 u70 70) u101 101),Z5871,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z2783 u117 117),(R Z7206 u74 74),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3645⟩⟩,⟨⟨⟨Z378,Z3873,Z378,Z378⟩,⟨Z1402,Z5083,Z1402,Z1402⟩,⟨Z2217,(R Z6234 u77 77),Z2217,Z2217⟩,⟨Z3113,(R (R Z7539 u37 37) u101 101),Z3113,Z3113⟩⟩,⟨⟨Z695,Z4169,Z695,Z695⟩,⟨Z1570,Z5267,Z1570,Z1570⟩,⟨(R u48 Z2352 48),(R (R Z6571 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3323⟩,⟨⟨Z1003,Z4593,Z1003,Z1003⟩,⟨(R (R Z1789 u3 3) u51 51),Z5671,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6958 u70 70),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3505⟩,⟨⟨(R u32 Z1221 32),Z4800,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u71 71),Z5996,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2833,(R Z7256 u74 74),Z2833,Z2833⟩,Z3686⟩⟩,⟨⟨⟨Z518,Z3977,Z518,Z518⟩,⟨(R u32 Z1431 32),Z5138,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2240,(R Z6306 u77 77),Z2240,Z2240⟩,⟨(R Z3155 u117 117),(R (R Z7607 u37 37) u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z749,Z4245,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5368,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R (R Z6621 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3384⟩,⟨⟨Z1029,Z4661,Z1029,Z1029⟩,⟨Z1840,Z5730,Z1840,Z1840⟩,⟨(R u116 Z2672 116),(R (R (R Z7060 u37 37) u71 71) u101 101),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3542⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z4875,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6063 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),Z7319,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3763,Z158,Z158⟩,⟨(R (R Z1301 u73 73) u81 81),Z4905,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),(R Z6076 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2942 u122 122),(R (R Z7345 u37 37) u101 101),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3991,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5143,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u58 Z3164 58),Z7626,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4293,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1627 32),Z5431,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),(R (R Z6627 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3394⟩,⟨⟨(R u85 Z1070 85),Z4687,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1847 116),Z5744,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7088 u71 71),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3561⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3827,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1355 u122 122),Z4979,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2136,(R Z6134 u71 71),Z2136,Z2136⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7415 u37 37) u77 77) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z580,Z4047,Z580,Z580⟩,⟨(R u85 Z1497 85),Z5192,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2286 112),Z6406,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3225,(R (R Z7771 u37 37) u101 101),Z3225,Z3225⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4405,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5468,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z6799,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨Z1134,Z4733,Z1134,Z1134⟩,⟨Z1944,Z5836,Z1944,Z1944⟩,⟨(R Z2759 u50 50),(R Z7154 u71 71),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3858,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1382,Z5064,Z1382,Z1382⟩,⟨Z2197,(R Z6178 u74 74),Z2197,Z2197⟩,⟨Z3052,Z7497,Z3052,Z3052⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4119,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5252,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6534,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7825,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z4493,Z967,Z967⟩,⟨(R (R Z1737 u2 2) u50 50),Z5592,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z6903 u70 70) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3467⟩,⟨⟨(R Z1199 u71 71),Z4768,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1996,Z5951,Z1996,Z1996⟩,⟨Z2795,(R (R (R Z7219 u37 37) u74 74) u101 101),Z2795,Z2795⟩,Z3656⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3878,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1409,Z5103,Z1409,Z1409⟩,⟨Z2227,Z6260,Z2227,Z2227⟩,⟨Z3125,Z7550,Z3125,Z3125⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4203,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1578 32),Z5287,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z6584,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3328⟩,⟨⟨Z1016,Z4615,Z1016,Z1016⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5686,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R (R Z6993 u37 37) u70 70) u101 101),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3514⟩,⟨⟨(R u96 Z1238 96),Z4808,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7270 u37 37) u74 74) u101 101),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3769,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4923,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2105 u9 9),(R Z6100 u70 70),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u58 Z2965 58),(R (R Z7362 u37 37) u101 101),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z548,Z4003,Z548,Z548⟩,⟨(R u96 Z1456 96),Z5147,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6349,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,(R (R Z7707 u37 37) u101 101),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4333,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z5435,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),Z6648,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3412⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4697,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u116 Z1852 116),Z5785,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2686 49),(R (R (R Z7099 u37 37) u71 71) u101 101),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3575⟩⟩,⟨⟨⟨Z267,Z3831,Z267,Z267⟩,⟨(R (R Z1359 u74 74) u122 122),Z5001,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u58 Z2150 58),(R (R (R Z6139 u37 37) u71 71) u101 101),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3031,(R (R (R Z7445 u37 37) u77 77) u101 101),Z3031,Z3031⟩⟩,⟨⟨Z590,Z4055,Z590,Z590⟩,⟨Z1505,Z5211,Z1505,Z1505⟩,⟨Z2301,(R (R Z6419 u37 37) u101 101),Z2301,Z2301⟩,⟨Z3236,Z7777,Z3236,Z3236⟩⟩,⟨⟨Z927,Z4433,Z927,Z927⟩,⟨(R u96 Z1654 96),Z5501,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2459 48),(R (R Z6840 u37 37) u101 101),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3446⟩,⟨⟨Z1154,Z4745,Z1154,Z1154⟩,⟨Z1950,Z5852,Z1950,Z1950⟩,⟨Z2775,(R Z7178 u74 74),Z2775,Z2775⟩,Z3632⟩⟩,⟨⟨⟨Z357,Z3862,Z357,Z357⟩,⟨Z1389,Z5068,Z1389,Z1389⟩,⟨Z2204,(R Z6198 u74 74),Z2204,Z2204⟩,⟨(R u116 Z3086 116),(R (R Z7514 u37 37) u101 101),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z676,Z4139,Z676,Z676⟩,⟨(R u96 Z1549 96),Z5260,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z6539 u37 37) u101 101),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4511,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5618,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R (R (R (R Z6909 u37 37) u70 70) u74 74) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3493⟩,⟨⟨(R u32 Z1209 32),Z4775,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,(R Z5962 u74 74),Z2002,Z2002⟩,⟨Z2807,(R Z7239 u74 74),Z2807,Z2807⟩,Z3672⟩⟩,⟨⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1413,Z5110,Z1413,Z1413⟩,⟨Z2231,Z6274,Z2231,Z2231⟩,⟨Z3134,Z7590,Z3134,Z3134⟩⟩,⟨⟨Z736,Z4221,Z736,Z736⟩,⟨(R u32 Z1582 32),Z5303,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R (R Z6602 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3337⟩,⟨⟨Z1021,Z4629,Z1021,Z1021⟩,⟨Z1820,Z5703,Z1820,Z1820⟩,⟨(R u116 Z2665 116),(R (R (R Z7012 u37 37) u70 70) u101 101),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3531⟩,⟨⟨(R u96 Z1245 96),Z4831,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R (R Z6036 u70 70) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2865 u52 52),(R Z7293 u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨Z184,Z3801,Z184,Z184⟩,⟨(R u58 Z1317 58),Z4931,(R u58 Z1317 58),(R u58 Z1317 58)⟩,⟨Z2110,(R (R Z6110 u71 71) u77 77),Z2110,Z2110⟩,⟨Z2999,(R (R Z7375 u37 37) u101 101),Z2999,Z2999⟩⟩,⟨⟨(R Z561 u73 73),Z4019,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1472,Z5167,Z1472,Z1472⟩,⟨(R u112 Z2269 112),Z6362,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3205 u122 122),Z7713,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4361,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5439,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),Z6700,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3420⟩,⟨⟨(R Z1116 u21 21),Z4715,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1858 116),Z5816,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2736,(R (R (R Z7120 u37 37) u71 71) u101 101),Z2736,Z2736⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3848,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1371,Z5056,Z1371,Z1371⟩,⟨(R Z2183 u122 122),(R Z6156 u71 71),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3038,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3038,Z3038⟩⟩,⟨⟨(R Z613 u74 74),Z4087,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1519,Z5230,Z1519,Z1519⟩,⟨Z2308,Z6446,Z2308,Z2308⟩,⟨Z3259,(R (R Z7801 u37 37) u101 101),Z3259,Z3259⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4451,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5537,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2468 48),(R (R Z6859 u37 37) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3455⟩,⟨⟨(R Z1172 u21 21),Z4752,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5867,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2780,(R (R (R (R Z7194 u37 37) u74 74) u77 77) u101 101),Z2780,Z2780⟩,Z3641⟩⟩,⟨⟨⟨Z374,Z3868,Z374,Z374⟩,⟨Z1398,Z5072,Z1398,Z1398⟩,⟨Z2211,(R Z6206 u74 74),Z2211,Z2211⟩,⟨Z3107,(R (R Z7531 u37 37) u101 101),Z3107,Z3107⟩⟩,⟨⟨Z680,Z4157,Z680,Z680⟩,⟨(R u96 Z1559 96),Z5264,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z6566,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3320⟩,⟨⟨Z995,Z4545,Z995,Z995⟩,⟨Z1770,Z5652,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z6946 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3500⟩,⟨⟨(R u32 Z1216 32),Z4792,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5978,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2821,(R (R (R Z7249 u37 37) u74 74) u101 101),Z2821,Z2821⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3886,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5127,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2237,(R Z6294 u77 77),Z2237,Z2237⟩,⟨Z3147,Z7598,Z3147,Z3147⟩⟩,⟨⟨Z740,Z4235,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5309,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R (R Z6614 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3357⟩,⟨⟨(R u116 Z1025 116),Z4645,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨(R u116 Z2669 116),(R (R Z7042 u71 71) u74 74),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3538⟩,⟨⟨(R Z1275 u9 9),Z4863,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2058 112),(R Z6048 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z2872 116),(R (R Z7312 u37 37) u101 101),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3821,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1328,Z4947,Z1328,Z1328⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6120 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3018,(R Z7404 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4031,Z565,Z565⟩,⟨(R Z1487 u21 21),Z5184,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2279 112),(R (R Z6372 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3210 u122 122),(R (R Z7744 u37 37) u101 101),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4387,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1646 96),Z5454,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6740 u37 37) u71 71) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3430⟩,⟨⟨(R u85 Z1122 85),Z4723,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1866,Z5830,Z1866,Z1866⟩,⟨Z2748,(R (R (R Z7147 u37 37) u71 71) u101 101),Z2748,Z2748⟩,Z3613⟩⟩,⟨⟨⟨Z320,Z3854,Z320,Z320⟩,⟨Z1376,Z5060,Z1376,Z1376⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6168 u71 71),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z3047 u115 115),(R Z7473 u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z621,Z4103,Z621,Z621⟩,⟨(R u32 Z1523 32),Z5240,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2317 u37 37),(R (R Z6504 u37 37) u101 101),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3264,(R (R Z7811 u37 37) u101 101),Z3264,Z3264⟩⟩,⟨⟨(R Z958 u51 51),Z4463,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1712,Z5561,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R (R Z6887 u70 70) u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3462⟩,⟨⟨(R u85 Z1185 85),Z4758,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1976 u70 70),Z5872,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2784 u117 117),(R (R (R Z7207 u37 37) u74 74) u101 101),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3647⟩⟩,⟨⟨⟨Z379,Z3874,Z379,Z379⟩,⟨Z1403,Z5089,Z1403,Z1403⟩,⟨Z2219,Z6238,Z2219,Z2219⟩,⟨Z3114,(R (R Z7541 u37 37) u101 101),Z3114,Z3114⟩⟩,⟨⟨Z697,Z4171,Z697,Z697⟩,⟨(R u32 Z1573 32),Z5272,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3324⟩,⟨⟨Z1010,Z4601,Z1010,Z1010⟩,⟨(R (R Z1791 u3 3) u51 51),Z5679,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),(R (R (R Z6963 u37 37) u70 70) u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R u96 Z1229 96),Z4802,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R Z5998 u37 37) u101 101),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7257 u37 37) u74 74) u101 101),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3697⟩⟩,⟨⟨⟨Z519,Z3979,Z519,Z519⟩,⟨(R u32 Z1432 32),Z5139,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2241,(R Z6308 u77 77),Z2241,Z2241⟩,⟨(R Z3156 u117 117),(R (R Z7608 u37 37) u101 101),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z769,Z4247,Z769,Z769⟩,⟨(R u96 Z1606 96),Z5414,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R (R Z6623 u37 37) u101 101),Z2401,Z2401⟩,Z3385⟩,⟨⟨(R u116 Z1030 116),Z4665,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1843 u52 52),Z5731,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2673 116),(R (R Z7069 u71 71) u77 77),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3553⟩,⟨⟨Z1281,Z4882,Z1281,Z1281⟩,⟨(R u112 Z2067 112),(R Z6066 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2934 113),Z7323,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨(R Z1302 u81 81),Z4910,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),(R Z6084 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u58 Z2958 58),(R (R Z7354 u37 37) u101 101),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3993,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5144,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3167,(R (R Z7689 u37 37) u101 101),Z3167,Z3167⟩⟩,⟨⟨(R Z775 u71 71),Z4307,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u32 Z1628 32),Z5432,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R (R Z6628 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3395⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4689,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7091 u71 71),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3564⟩⟩,⟨⟨⟨Z261,Z3828,Z261,Z261⟩,⟨(R (R Z1356 u74 74) u122 122),Z4983,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨(R u58 Z2144 58),(R Z6136 u71 71),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3026,(R Z7418 u77 77),Z3026,Z3026⟩⟩,⟨⟨Z581,Z4049,Z581,Z581⟩,⟨Z1499,Z5197,Z1499,Z1499⟩,⟨(R u112 Z2287 112),Z6410,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3233,(R (R Z7772 u37 37) u101 101),Z3233,Z3233⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4415,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1651 96),Z5469,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),Z6805,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩,⟨⟨Z1139,Z4734,Z1139,Z1139⟩,⟨(R Z1945 u37 37),Z5837,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2771,(R Z7156 u71 71),Z2771,Z2771⟩,Z3618⟩⟩,⟨⟨⟨Z353,Z3859,Z353,Z353⟩,⟨Z1383,Z5065,Z1383,Z1383⟩,⟨Z2199,(R Z6182 u74 74),Z2199,Z2199⟩,⟨(R u58 Z3055 58),Z7499,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4121,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5253,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2342 u101 101),Z6536,(R Z2342 u101 101),(R Z2342 u101 101)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4499,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1749,Z5597,Z1749,Z1749⟩,⟨(R u112 Z2479 112),(R (R Z6904 u70 70) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3488⟩,⟨⟨Z1201,Z4769,Z1201,Z1201⟩,⟨Z1997,(R Z5954 u70 70),Z1997,Z1997⟩,⟨Z2796,(R Z7220 u74 74),Z2796,Z2796⟩,Z3658⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3879,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1410,Z5104,Z1410,Z1410⟩,⟨Z2228,(R (R Z6262 u37 37) u101 101),Z2228,Z2228⟩,⟨(R Z3130 u57 57),Z7562,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4207,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1579 32),Z5290,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),Z6588,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3331⟩,⟨⟨Z1017,Z4619,Z1017,Z1017⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5692,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2554 113),(R (R (R Z7001 u37 37) u70 70) u101 101),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3515⟩,⟨⟨(R u96 Z1241 96),Z4809,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6026,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R (R (R Z7271 u37 37) u74 74) u101 101),Z2840,Z2840⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3771,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6102 u71 71) u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R (R Z7370 u37 37) u101 101),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,⟨(R u96 Z1457 96),Z5152,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6351,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3193,(R (R Z7708 u37 37) u101 101),Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4341,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z5436,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),Z6652,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3413⟩,⟨⟨Z1095,Z4701,Z1095,Z1095⟩,⟨(R u116 Z1854 116),Z5788,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2692 49),(R Z7102 u71 71),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3832,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1360,Z5007,Z1360,Z1360⟩,⟨(R u58 Z2156 58),(R (R (R Z6140 u37 37) u71 71) u101 101),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3032,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z591,Z4059,Z591,Z591⟩,⟨(R u85 Z1507 85),Z5217,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2302,(R (R Z6420 u37 37) u101 101),Z2302,Z2302⟩,⟨Z3248,Z7781,Z3248,Z3248⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4435,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5505,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3451⟩,⟨⟨Z1167,Z4746,Z1167,Z1167⟩,⟨Z1962,Z5856,Z1962,Z1962⟩,⟨Z2776,(R (R (R Z7180 u37 37) u74 74) u101 101),Z2776,Z2776⟩,Z3633⟩⟩,⟨⟨⟨Z359,Z3863,Z359,Z359⟩,⟨Z1390,Z5069,Z1390,Z1390⟩,⟨Z2205,(R (R (R Z6201 u37 37) u74 74) u101 101),Z2205,Z2205⟩,⟨(R u116 Z3087 116),Z7520,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z677,Z4145,Z677,Z677⟩,⟨(R u96 Z1556 96),Z5261,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6540 u37 37) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3317⟩,⟨⟨Z989,Z4519,Z989,Z989⟩,⟨(R (R Z1762 u66 66) u97 97),Z5624,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6918 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3495⟩,⟨⟨(R u32 Z1210 32),Z4778,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,(R Z5964 u74 74),Z2009,Z2009⟩,⟨(R Z2810 u51 51),(R (R (R Z7240 u37 37) u74 74) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3674⟩⟩,⟨⟨⟨Z478,Z3883,Z478,Z478⟩,⟨(R u32 Z1418 32),Z5116,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2233,Z6288,Z2233,Z2233⟩,⟨Z3137,Z7592,Z3137,Z3137⟩⟩,⟨⟨Z737,Z4225,Z737,Z737⟩,⟨(R u96 Z1599 96),Z5304,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R (R Z6604 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3339⟩,⟨⟨(R u116 Z1022 116),Z4633,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1822,Z5704,Z1822,Z1822⟩,⟨(R u116 Z2666 116),(R (R (R Z7014 u37 37) u70 70) u101 101),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3533⟩,⟨⟨(R u96 Z1247 96),Z4843,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R Z6038 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2866 u52 52),(R (R (R Z7299 u37 37) u77 77) u101 101),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨Z185,Z3806,Z185,Z185⟩,⟨Z1324,Z4932,Z1324,Z1324⟩,⟨Z2112,(R Z6114 u71 71),Z2112,Z2112⟩,⟨Z3005,(R (R Z7376 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4021,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1476,Z5173,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6366,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3206 u122 122),(R (R Z7733 u37 37) u101 101),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4363,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5440,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),Z6712,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3422⟩,⟨⟨(R Z1117 u21 21),Z4717,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1859,Z5824,Z1859,Z1859⟩,⟨Z2742,(R (R (R Z7129 u37 37) u71 71) u101 101),Z2742,Z2742⟩,Z3594⟩⟩,⟨⟨⟨Z308,Z3849,Z308,Z308⟩,⟨Z1373,Z5057,Z1373,Z1373⟩,⟨(R Z2184 u74 74),(R Z6162 u71 71),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3041,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3041,Z3041⟩⟩,⟨⟨(R Z614 u74 74),Z4091,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1520 32),Z5235,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,Z6448,Z2311,Z2311⟩,⟨Z3260,(R (R Z7802 u37 37) u101 101),Z3260,Z3260⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4455,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5540,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2471 48),(R (R Z6861 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3456⟩,⟨⟨(R u85 Z1175 85),Z4754,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5869,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R Z2781 u117 117),(R Z7202 u74 74),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3642⟩⟩,⟨⟨⟨Z375,Z3869,Z375,Z375⟩,⟨Z1400,Z5075,Z1400,Z1400⟩,⟨Z2212,(R Z6226 u74 74),Z2212,Z2212⟩,⟨Z3108,Z7535,Z3108,Z3108⟩⟩,⟨⟨Z692,Z4159,Z692,Z692⟩,⟨(R u96 Z1560 96),Z5265,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R (R Z6569 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3321⟩,⟨⟨Z997,Z4549,Z997,Z997⟩,⟨(R Z1786 u51 51),Z5658,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u49 Z2500 49),(R Z6948 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3501⟩,⟨⟨(R u32 Z1218 32),Z4794,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5986,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2822,(R Z7253 u74 74),Z2822,Z2822⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3973,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5133,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,(R Z6295 u77 77),Z2238,Z2238⟩,⟨(R Z3152 u117 117),Z7603,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z747,Z4237,Z747,Z747⟩,⟨(R u96 Z1603 96),Z5314,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R (R Z6615 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3372⟩,⟨⟨Z1027,Z4647,Z1027,Z1027⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨(R u116 Z2670 116),(R (R (R (R Z7045 u37 37) u71 71) u74 74) u101 101),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3539⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z4868,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),(R Z6050 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2890,Z7313,Z2890,Z2890⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3823,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1335,Z4953,Z1335,Z1335⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6126 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7407 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4041,Z567,Z567⟩,⟨(R Z1488 u21 21),Z5185,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2280 112),Z6374,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,(R (R Z7746 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4389,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1647 96),Z5459,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨(R u85 Z1126 85),Z4727,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1924,Z5831,Z1924,Z1924⟩,⟨Z2749,(R (R (R Z7148 u37 37) u71 71) u101 101),Z2749,Z2749⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3855,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1378,Z5061,Z1378,Z1378⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6170 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3049 u115 115),Z7492,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z622,Z4107,Z622,Z622⟩,⟨(R u32 Z1530 32),Z5241,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2318,Z6508,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7813 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4467,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R (R Z6888 u70 70) u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3463⟩,⟨⟨(R u85 Z1187 85),Z4760,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1977,Z5875,Z1977,Z1977⟩,⟨(R Z2785 u117 117),(R Z7208 u74 74),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3875,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1406,Z5091,Z1406,Z1406⟩,⟨Z2224,Z6239,Z2224,Z2224⟩,⟨Z3115,(R (R Z7542 u37 37) u101 101),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z4181,(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1574 32),Z5277,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z6574,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3325⟩,⟨⟨(R Z1011 u52 52),Z4605,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1796,Z5681,Z1796,Z1796⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6970 u70 70),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3508⟩,⟨⟨(R u96 Z1232 96),Z4803,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z7265 u37 37) u74 74) u101 101),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3699⟩⟩,⟨⟨⟨Z522,Z3981,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5140,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R Z6314 u77 77),Z2242,Z2242⟩,⟨(R Z3157 u117 117),(R (R Z7610 u37 37) u101 101),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4249,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1607 96),Z5417,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R (R Z6624 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3388⟩,⟨⟨(R u116 Z1031 116),Z4671,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1844 u52 52),Z5733,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2674 116),(R Z7082 u71 71),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3555⟩,⟨⟨Z1284,Z4900,Z1284,Z1284⟩,⟨(R u112 Z2070 112),(R Z6068 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R (R Z7324 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32413 ok32413)
