import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23710 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954852741804097566) (lf 90117) (lf 90117)) (node (lf 417829) (lf 8043735265026314502172) (lf 417829) (lf 417829)) (node (lf 121510330785989) (lf 1098953083654012936) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658419772) (lf 1107976775717503014) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 24740957921293) (lf 981884785264377910) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107357) (lf 8043699245025388494892) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 9529753614) (lf 8389369885) (lf 8389369885)) (node (lf 3244315) (lf 1126007667169984562) (lf 3244315) (lf 3244315))) (node (node (lf 100615985504407) (lf 1080983768276009050) (lf 100615985504407) (lf 100615985504407)) (node (lf 47834058006599) (lf 9298239979323086733370) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121098345) (lf 134150485868566) (lf 8121098345) (lf 8121098345)) (lf 3277139)) (node (node (lf 31338833174565) (lf 837753099346460696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1318948) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 11140382756) (lf 8389566549) (lf 8389566549)) (lf 927831143100301328))) (node (node (node (lf 106501) (lf 918841537642201128) (lf 106501) (lf 106501)) (node (lf 135802102669479) (lf 9372026940224896368670) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 891787497708077064) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14093889002893577470046) (lf 13153894450) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 7527046286980775231620) (lf 1116994973108994106) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8523341855) (lf 8043618181331607306286) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 115458251046926) (lf 6376054863) (lf 6376054863)) (node (lf 3457321) (lf 134148204068914) (lf 3457321) (lf 3457321))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912455614661) (lf 9371927886321861476428) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 9076680872263355498518) (lf 68727060930605) (lf 68727060930605)) (lf 3539297)) (node (node (lf 101166882300040) (lf 9371873814539030609944) (lf 101166882300040) (lf 101166882300040)) (node (lf 14966972615) (lf 17248911468) (lf 14966972615) (lf 14966972615)) (node (lf 66528440148023) (lf 108856349179940) (lf 66528440148023) (lf 66528440148023)) (lf 878301993096364056))) (node (node (node (lf 2617434119) (lf 900827139401121836) (lf 2617434119) (lf 2617434119)) (node (lf 466985) (lf 9371846801737359360040) (lf 466985) (lf 466985)) (node (lf 16711885001) (lf 747674506507878412) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 115462009143366) (lf 2105599) (lf 2105599))) (node (node (lf 1187857) (lf 1144024269602144328) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 9371864823832450269238) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 909805197034340366) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 7748542346939895201862) (lf 3391803) (lf 3391803))) (node (node (lf 990895282853224588) (lf 7526974227183351070744) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120410416455883) (lf 1144046255204073558) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298240007367613317292) (lf 3355738138) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539321)) (node (node (lf 105015105872015) (lf 7822176177757792567324) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 1098993765584617505) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955257345633878072) (lf 1098987168514752548) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1144021517937393688))) (node (node (node (lf 110512261177481) (lf 900827139535339566) (lf 110512261177481) (lf 110512261177481)) (node (lf 137451705696443) (lf 7527091331768779194412) (lf 137451705696443) (lf 137451705696443)) (node (lf 9224371956933029675210) (lf 76972793675788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 137453047332946) (lf 3383707) (lf 3383707))) (node (node (lf 5704491033) (lf 1144027565989544014) (lf 5704491033) (lf 5704491033)) (node (lf 1613893) (lf 7822338323837052616762) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 747680004871340054) (lf 1925315) (lf 1925315)) (lf 3457353)) (node (node (lf 270361) (lf 8855211858086892765208) (lf 270361) (lf 270361)) (node (lf 130306155323595) (lf 17248124940) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279994892218925104) (lf 16375513114) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473791)) (node (node (lf 91882494582086001678942224) (lf 7379535384781250838556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410819158163) (lf 675614713312362504) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204713140467) (lf 1126035154961088548) (lf 140204713140467) (lf 140204713140467)) (lf 89620667351068)))) (node (node (node (node (lf 1335429) (lf 981891931754414110) (lf 1335429) (lf 1335429)) (node (lf 11363716799950966112292) (lf 9372026939125384740892) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 134705007206597) (lf 7305658325498614562824) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067245805) (lf 9002893904764476096550) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 112709673787531) (lf 1135007172595253302) (lf 112709673787531) (lf 112709673787531)) (node (lf 16980091037) (lf 8043708252224643252268) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 78072305188878) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 1107994367903711282) (lf 3375389) (lf 3375389))) (node (node (lf 100065759912082) (lf 1117024659922944112) (lf 100065759912082) (lf 100065759912082)) (node (lf 13423403202) (lf 9371864833728054919240) (lf 13423403202) (lf 13423403202)) (node (lf 66528037642313) (lf 891795194289471510) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)) (node (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322848423588720590862) (lf 115454224138273) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104933028069) (lf 1062940778772611108) (lf 139104933028069) (lf 139104933028069)) (lf 1080953530431176720))) (node (node (node (lf 565253) (lf 92369916182568) (lf 565253) (lf 565253)) (node (lf 135802505322647) (lf 7527055300772736909352) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 1125974681821003784) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893308837950) (lf 852018) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 43432789811215) (lf 927851485340483656) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325179) (lf 8043735274921919152174) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 137448483930126) (lf 6375989279) (lf 6375989279)) (node (lf 3522863) (lf 1108015258624950322) (lf 3522863) (lf 3522863))) (node (node (lf 50031738740763) (lf 9371765723749927010320) (lf 50031738740763) (lf 50031738740763)) (node (lf 119310502125705) (lf 954876376472256590) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 9076689879462610255894) (lf 139104127639757) (lf 139104127639757)) (lf 3457393)) (node (node (lf 130304007577741) (lf 9371900836136794882072) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 135247849472033) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672243) (lf 129749620244516) (lf 140204444672243) (lf 140204444672243)) (lf 900827138058944536))) (node (node (node (lf 22541666230281) (lf 954857689941966892) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639513) (lf 8043699242826365239336) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 76972793561100) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 135253218738246) (lf 3162371) (lf 3162371))) (node (node (lf 82209907356971112272592904) (lf 112161125482572) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1548473) (lf 9298113876334496874550) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 10066542614) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 9224317901636362715206) (lf 3440961) (lf 3440961))) (node (node (lf 52231030431767) (lf 9297861658262689251352) (lf 52231030431767) (lf 52231030431767)) (node (lf 8634004080183119200394) (lf 9372026973210245202010) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114734767) (lf 137447141048346) (lf 17114734767) (lf 17114734767)) (lf 3277179)) (node (node (lf 855780697969049742) (lf 7379472334386467536924) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 135247849914401) (lf 14027432137) (lf 14027432137)) (node (lf 136905641107641) (lf 1126010965704917028) (lf 136905641107641) (lf 136905641107641)) (lf 774708756574732316))) (node (node (node (lf 900812294115631236) (lf 981880387217866798) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16778772667) (lf 7379535393577343860780) (lf 16778772667) (lf 16778772667)) (node (lf 1126020867820241098) (lf 9076689873965052117004) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3457297) (lf 16778215528) (lf 3457297) (lf 3457297))) (node (node (lf 696325) (lf 981901280086278228) (lf 696325) (lf 696325)) (node (lf 1459212463857270853) (lf 9371864826031473524794) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1597603) (lf 7748380190965030502422) (lf 1597603) (lf 1597603)) (lf 3244363)) (node (node (lf 1319065) (lf 783709903817916440) (lf 1319065) (lf 1319065)) (node (lf 112713566560397) (lf 141296773840910) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011597390000) (lf 134148203626522) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 878285499884830736)) (node (node (lf 16174686383) (lf 8043618171436002656284) (lf 16174686383) (lf 16174686383)) (node (lf 8929206032956583854226) (lf 7231799291609604079624) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139105067229371) (lf 11140923430) (lf 139105067229371) (lf 139105067229371)) (lf 1134996726765027356)))) (node (node (node (node (lf 1597579) (lf 783718705078321192) (lf 1597579) (lf 1597579)) (node (lf 65425170161715) (lf 7822239229252087496734) (lf 65425170161715) (lf 65425170161715)) (node (lf 1098997070630109380) (lf 9076545756577952743432) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067180221) (lf 7748542329347709157414) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 112710479126669) (lf 900827140340645946) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341807) (lf 9371900847131911159852) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 7231871352502177021966) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 1098989367538040882) (lf 3408159) (lf 3408159))) (node (node (lf 1677910025) (lf 1144050655733727352) (lf 1677910025) (lf 1677910025)) (node (lf 57729259987013) (lf 9371927884122838220872) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941739) (lf 1062931982679687190) (lf 1941739) (lf 1941739)) (lf 3391835)) (node (node (lf 89464347826477860678565896) (lf 9371846792941266337816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448519) (lf 409633) (lf 14027448519) (lf 14027448519)) (node (lf 1135043461982863588) (lf 13556596772) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 734172511369134104))) (node (node (node (lf 13221601413) (lf 1116985077504344104) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974287310998) (lf 819747496929968168) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 891787499989942280) (lf 5973385289) (lf 5973385289)) (node (lf 17114783967) (lf 108864805060676) (lf 17114783967) (lf 17114783967))) (node (node (lf 113810124972175) (lf 109964249710664) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819226783) (lf 7379535399074901999670) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 1062927584633176078) (lf 14967070879) (lf 14967070879)) (node (lf 3309875) (lf 1126035154961088562) (lf 3309875) (lf 3309875))) (node (node (lf 10404369013426501148682) (lf 9372026932528314974224) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 972891882211819656) (lf 9372081009808703979598) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104396091597) (lf 9002920917566147346454) (lf 139104396091597) (lf 139104396091597)) (lf 3309941)) (node (node (lf 129754184654988) (lf 9298140881439586730008) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583965263) (lf 1126007667169984545) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822262) (lf 891820483057057828) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 954852741401444376))) (node (node (node (lf 79790579942186610048679940) (lf 981891932693938220) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524441) (lf 9371900844932887904296) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 8707610877302113878028) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293443) (lf 129755928952906) (lf 3293443) (lf 3293443))) (node (node (lf 79724190736521) (lf 1117004868713644108) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105529) (lf 9371927874227233570870) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 10066624534) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 9076897092324469669996) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 711652309779857432) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535388921925) (lf 9298276037806919712880) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654084772046) (lf 1107976775717404698) (lf 139654084772046) (lf 139654084772046)) (lf 3441021)) (node (node (lf 3288719377) (lf 8043555121041219354652) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 1108019656671526945) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410180837560) (lf 1126015363751493668) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 837759151358033948))) (node (node (node (lf 5033271307) (lf 837769597188259894) (lf 5033271307) (lf 5033271307)) (node (lf 4094124061) (lf 9297996777246626889772) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 9076897039547911536652) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 137455329034356) (lf 3277079) (lf 3277079))) (node (node (lf 47832447000599) (lf 1144030866671910996) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747322053) (lf 9298113878533520130106) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 9076545764274534137878) (lf 16443547845) (lf 16443547845)) (lf 3391821)) (node (node (lf 1315075283132653572) (lf 7379517368183718068248) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 130306155323533) (lf 141297311350806) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846348531) (lf 945863679390810138) (lf 16846348531) (lf 16846348531)) (lf 774708755769425936)) (node (node (lf 11879653521) (lf 7822338307344378200092) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 9076473698983914684424) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372081034555501134042) (lf 137450094542886) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 756694358199435294)))) (node (node (node (node (lf 1089541) (lf 878304193193394216) (lf 1089541) (lf 1089541)) (node (lf 65424633159703) (lf 900806792664645662) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9127657480) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 9224317884044176670758) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6346382602072256233604) (lf 102265520832570) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228309023) (lf 9371927868729675431980) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 9529868302) (lf 6376087639) (lf 6376087639)) (node (lf 3522847) (lf 1098993765584617522) (lf 3522847) (lf 3522847))) (node (node (lf 972865490711134344) (lf 6198808649475800924176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 57729259970569) (lf 8043735291414593568844) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925323) (lf 7305793441184017317910) (lf 1925323) (lf 1925323)) (lf 3440993)) (node (node (lf 101166882300070) (lf 9371864807339775852568) (lf 101166882300070) (lf 101166882300070)) (node (lf 113813078204559) (lf 17248600134) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982748884) (lf 16375513124) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 774708756306296856))) (node (node (node (lf 4764803079) (lf 783720904101576748) (lf 4764803079) (lf 4764803079)) (node (lf 466999) (lf 9297996775047603634216) (lf 466999) (lf 466999)) (node (lf 8120901657) (lf 78074720927756) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 134153572876356) (lf 1056895) (lf 1056895))) (node (node (lf 783713206245908618) (lf 1117002669690388552) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 499745) (lf 900819986804178998) (lf 499745) (lf 499745)) (node (lf 778333) (lf 7748515294555805351950) (lf 778333) (lf 778333)) (node (lf 3424567) (lf 945863680867319876) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280076) (lf 6346382606463792283672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50032947060747) (lf 9298140914424935563348) (lf 50032947060747) (lf 50032947060747)) (node (lf 9298240007368016167084) (lf 1107967979624923158) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424633)) (node (node (lf 11142112670088899641358) (lf 7526983236581629083676) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448785) (lf 1157562556476244038) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 1098986069003108388) (lf 2039929) (lf 2039929)) (lf 1080953530968047640))) (node (node (node (lf 110511187370117) (lf 1144008874291871788) (lf 110511187370117) (lf 110511187370117)) (node (lf 67623924949019) (lf 9372026945722454507560) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 108861046964236) (lf 138003542139091) (lf 138003542139091)) (node (lf 3449251) (lf 14093713490) (lf 3449251) (lf 3449251))) (node (node (lf 7674638256168252833928) (lf 113260637110350) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1614019) (lf 7822320309438543102010) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 945838390623109142) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 999903581619609742) (lf 756688306053644312) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59928551710733) (lf 17247830049) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 13556596762) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 7583703085) (lf 7379517370382741323804) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 9076428662987640897544) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 137447141605412) (lf 68727731871803) (lf 68727731871803)) (lf 918841536836894748))) (node (node (node (lf 9597722763) (lf 927841589735833654) (lf 9597722763) (lf 9597722763)) (node (lf 4094009373) (lf 8043681230626878980140) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 9076473702282449567758) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 945863679390810162) (lf 3424537) (lf 3424537))) (node (node (lf 47832446984199) (lf 136350381572182) (lf 47832446984199) (lf 47832446984199)) (node (lf 7822338331541218279556) (lf 8855419042361449857082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 860199) (lf 111060741341206) (lf 860199) (lf 860199)) (lf 3457359)) (node (node (lf 95668787273890) (lf 8043600154838469885976) (lf 95668787273890) (lf 95668787273890)) (node (lf 8707854109071898132676) (lf 141303753916442) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 1098987168514752538) (lf 2007157) (lf 2007157)) (lf 900809545336029200)) (node (node (lf 168229171806259) (lf 9371864809538799108124) (lf 168229171806259) (lf 168229171806259)) (node (lf 7852433477) (lf 882780298319003656) (lf 7852433477) (lf 7852433477)) (node (lf 9372076526007534436538) (lf 945847186716246054) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 837759151492251678))))) (node (node (node (node (node (lf 141837671120900) (lf 954870333990141982) (lf 141837671120900) (lf 141837671120900)) (node (lf 7852154917) (lf 9298113862040845713436) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206611) (lf 1107960283042971656) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658288700) (lf 1125991174495420454) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 42333143965709) (lf 981891933365026870) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091067) (lf 9371864818334892130348) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 78068681310222) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 108858631045170) (lf 3277083) (lf 3277083))) (node (node (lf 100615985488019) (lf 1135026965952036954) (lf 100615985488019) (lf 100615985488019)) (node (lf 4899528711) (lf 9372026955618059157562) (lf 4899528711) (lf 4899528711)) (node (lf 7584161865) (lf 135249997512726) (lf 7584161865) (lf 7584161865)) (lf 3293523)) (node (node (lf 22542605918217) (lf 8043618169236979400728) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 2105380) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407239156768852) (lf 91262820859940) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 954852740864573456))) (node (node (node (lf 2483134469) (lf 927833893154439208) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669463) (lf 9372080983420424912926) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 74773770420232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093889002893577470014) (lf 13288128562) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 7527046286980976582788) (lf 1144016570873266234) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819325111) (lf 7822320302841473335342) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 9530310670) (lf 8523604055) (lf 8523604055)) (node (lf 3522857) (lf 135247849914418) (lf 3522857) (lf 3522857))) (node (node (lf 50031738724379) (lf 9371648630159615164432) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502125765) (lf 9372026965513663807564) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 9224254824853300346902) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 1417261) (lf 954846689658306584) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 17248977012) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523800663) (lf 111055640870948) (lf 8523800663) (lf 8523800663)) (lf 837759151089598488))) (node (node (node (lf 4764917767) (lf 918828892922937388) (lf 4764917767) (lf 4764917767)) (node (lf 466969) (lf 7600977385056530694184) (lf 466969) (lf 466969)) (node (lf 14564270233) (lf 9395535884) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 13288407110) (lf 2105597) (lf 2105597))) (node (node (lf 9346855575561) (lf 927853684363739212) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564857) (lf 7822347328837284118582) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 9076707889463073259534) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 9224281872839343685702) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 7822122132363240767512) (lf 1302559) (lf 1302559)) (node (lf 113813212455051) (lf 1144052852273938518) (lf 113813212455051) (lf 113813212455051)) (node (lf 17114734827) (lf 111055640756250) (lf 17114734827) (lf 17114734827)) (lf 3187075)) (node (node (lf 12819226791) (lf 8043537106642709839900) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 1157562557281550418) (lf 14027448521) (lf 14027448521)) (node (lf 136905775554777) (lf 1107994367903711268) (lf 136905775554777) (lf 136905775554777)) (lf 734173611149213724))) (node (node (node (lf 110512261243017) (lf 918829992434565166) (lf 110512261243017) (lf 110512261243017)) (node (lf 137451705696443) (lf 7822239236948668891180) (lf 137451705696443) (lf 137451705696443)) (node (lf 999920078253867210) (lf 1062926485121548300) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 15838576744) (lf 3211529) (lf 3211529))) (node (node (lf 696345) (lf 116559171993684) (lf 696345) (lf 696345)) (node (lf 46734412161093) (lf 918836584336949306) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 7231871356900223533078) (lf 1925283) (lf 1925283)) (lf 3490121)) (node (node (lf 270353) (lf 7379481339386699038744) (lf 270353) (lf 270353)) (node (lf 114912724082829) (lf 141296640262156) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177937) (lf 16509747226) (lf 16175177937) (lf 16175177937)) (lf 3506559)) (node (node (lf 11879702701) (lf 7527109337371195686940) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970819895490) (lf 6124994647185017716744) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204713140443) (lf 11140481062) (lf 140204713140443) (lf 140204713140443)) (lf 107212853395484)))) (node (node (node (node (lf 1597573) (lf 1134996726899245086) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 9372080982320913285148) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 7748380183268449107976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067245789) (lf 7748524314949199642662) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 112711552835723) (lf 1144014371850010678) (lf 112711552835723) (lf 112711552835723)) (node (lf 1135011022429847708) (lf 954857684774584364) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 14832804045) (lf 1107963581577854990) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 945866977925742642) (lf 3391773) (lf 3391773))) (node (node (lf 100066162573463) (lf 1135039058432458864) (lf 100066162573463) (lf 100066162573463)) (node (lf 13826056386) (lf 954873077937373256) (lf 13826056386) (lf 13826056386)) (node (lf 66528037642281) (lf 909809593067388950) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 57727112224777) (lf 900803494129762328) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 17247830052) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 409636) (lf 139104933028053) (lf 139104933028053)) (lf 1116982327450206224))) (node (node (node (lf 4630814725) (lf 981877088682983464) (lf 4630814725) (lf 4630814725)) (node (lf 135801968320663) (lf 8043564134837543878696) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 7305793433487435923464) (lf 5973401673) (lf 5973401673)) (node (lf 17114816759) (lf 15838576690) (lf 17114816759) (lf 17114816759))) (node (node (lf 43433863553039) (lf 954873083104755784) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 9298113871936450363438) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 882783596854001678) (lf 8523603999) (lf 8523603999)) (node (lf 3211569) (lf 1126029657402867762) (lf 3211569) (lf 3211569))) (node (node (lf 50031738707979) (lf 7822320286348798918672) (lf 50031738707979) (lf 50031738707979)) (node (lf 972891882211819716) (lf 8043735292514105196622) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 139104396091621) (lf 9224263832052555104278) (lf 139104396091621) (lf 139104396091621)) (lf 3482023)) (node (node (lf 130304812884109) (lf 981868287690981400) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 945863679390810145) (lf 1712209) (lf 1712209)) (node (lf 136905775538359) (lf 134148203626532) (lf 136905775538359) (lf 136905775538359)) (lf 918823944382414872))) (node (node (node (lf 40133852274697) (lf 954870334929666092) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639145) (lf 9371864816135868874792) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 1062926485121433612) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195139) (lf 137452242026566) (lf 3195139) (lf 3195139))) (node (node (lf 82209907429036952849072140) (lf 981896879892283468) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548465) (lf 9371900852629469298742) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 82466727739414) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 1107994367903989830) (lf 3473729) (lf 3473729))) (node (node (lf 86441664234464075638292494) (lf 9371648634557661675544) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8634058123378647646346) (lf 9298276025712291807322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16174932143) (lf 11140382746) (lf 16174932143) (lf 16174932143)) (lf 3375485)) (node (node (lf 1450033) (lf 7527046286976412385308) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 141303753916520) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410315284696) (lf 115455700910116) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 878296495806578716))) (node (node (node (lf 900812294652502148) (lf 981891932828155950) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1548349) (lf 7527109346167288709164) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868874) (lf 8707809035685718540300) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490065) (lf 135255768875116) (lf 3490065) (lf 3490065))) (node (node (lf 1237015) (lf 1080980469741125716) (lf 1237015) (lf 1237015)) (node (lf 1459208065542299652) (lf 7822347331036307374138) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1089999767986520226) (lf 747680008495218710) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3260747)) (node (node (lf 1319057) (lf 8043564126041450856472) (lf 1319057) (lf 1319057)) (node (lf 130306960629963) (lf 78073982910478) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577896691) (lf 135247849472026) (lf 16577896691) (lf 16577896691)) (lf 734172510832263184)) (node (node (lf 11879686313) (lf 7822320292945868685340) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970752647314) (lf 7305586267904576503816) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105067032763) (lf 129753513033766) (lf 139105067032763) (lf 139105067032763)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335443) (lf 819747502097350696) (lf 1335443) (lf 1335443)) (node (lf 30239992635415) (lf 9371765731446508404766) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 9127215112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664527069) (lf 8707809049979369701414) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 112711552868493) (lf 918836589504331834) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341791) (lf 1080958476085805100) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 747675610448707598) (lf 14832738461) (lf 14832738461)) (node (lf 3440927) (lf 1107996566926999602) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107210760) (lf 1144052854756982908) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 40136939708425) (lf 9372026963314640552008) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 1098960780235522070) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 97318121824393) (lf 7822338305145354944536) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448463) (lf 1318962) (lf 14027448463) (lf 14027448463)) (node (lf 1135043461982863572) (lf 14093533220) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 734173610880778264))) (node (node (node (lf 1006706695) (lf 1134999476013858856) (lf 1006706695) (lf 1006706695)) (node (lf 1107986675685179542) (lf 9371765736944066543656) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901717) (lf 945830695518486536) (lf 8120901717) (lf 8120901717)) (node (lf 17114783935) (lf 111063828348996) (lf 17114783935) (lf 17114783935))) (node (node (lf 113811198713999) (lf 981894680869027912) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325167) (lf 7822257256844736544822) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 1098956382189010958) (lf 17114587343) (lf 17114587343)) (node (lf 3326259) (lf 7453376426261984362564) (lf 3326259) (lf 3326259))) (node (node (lf 1286173) (lf 9372080975723843518480) (lf 1286173) (lf 1286173)) (node (lf 972891882211803272) (lf 981901273039814740) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104396091565) (lf 9076707893861119770646) (lf 139104396091565) (lf 139104396091565)) (lf 3252619)) (node (node (lf 129754989961356) (lf 9371927857734559154200) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465169) (lf 945864778902454305) (lf 5436465169) (lf 5436465169)) (node (lf 136356019716278) (lf 909834881834975268) (lf 136356019716278) (lf 136356019716278)) (lf 954870333587488792))) (node (node (node (lf 79791760605869319544422404) (lf 1080958479508570156) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16711622825) (lf 981877083784003624) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 9076545758776975998988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 134153975529546) (lf 3318163) (lf 3318163))) (node (node (lf 114910844559503) (lf 1135019267223158860) (lf 114910844559503) (lf 114910844559503)) (node (lf 2105521) (lf 9372026953419035902006) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 82466727821334) (lf 2105553) (lf 2105553)) (lf 3178821)) (node (node (lf 855771900802154638) (lf 9297870665461944008728) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 51132458688581) (lf 9372063014101892137072) (lf 51132458688581) (lf 51132458688581)) (node (lf 139654084772014) (lf 409626) (lf 139654084772014) (lf 139654084772014)) (lf 3473789)) (node (node (lf 7583703087) (lf 9371720694350722990108) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 1157562559697469558) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 129749620686884) (lf 2056315) (lf 2056315)) (lf 878304192388087836))) (node (node (node (lf 1812062219) (lf 900819991971561526) (lf 1812062219) (lf 1812062219)) (node (lf 499757) (lf 9371783753541599313964) (lf 499757) (lf 499757)) (node (lf 8389369947) (lf 6124994650483552600078) (lf 8389369947) (lf 8389369947)) (node (lf 3293463) (lf 137455463252086) (lf 3293463) (lf 3293463))) (node (node (lf 30238650327047) (lf 119857706909782) (lf 30238650327047) (lf 30238650327047)) (node (lf 125907840344261) (lf 9371900854828492554298) (lf 125907840344261) (lf 125907840344261)) (node (lf 134156258156740) (lf 10066739222) (lf 134156258156740) (lf 134156258156740)) (lf 3457357)) (node (node (lf 1368103) (lf 7600878297068635340824) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 2105370) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 1126007667169984538) (lf 16577880275) (lf 16577880275)) (lf 783715955024183312)) (node (node (lf 16174686377) (lf 918820091662532636) (lf 16174686377) (lf 16174686377)) (node (lf 5704933445) (lf 747672307484622856) (lf 5704933445) (lf 5704933445)) (node (lf 9372081034555501134010) (lf 882796790993535014) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 774708756708950046)))) (node (node (node (node (lf 73733) (lf 900812295390167080) (lf 73733) (lf 73733)) (node (lf 93696104730989123407855638) (lf 954849988193189918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 135249057988616) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513899808129212) (lf 1107976775717945382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7526974222789667537028) (lf 981886984287633466) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8523341879) (lf 9372026947921477763116) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 107761669537806) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 1108000964973576242) (lf 3178789) (lf 3178789))) (node (node (lf 972878685320454294) (lf 6346382602065745772560) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 99135164195684672269221896) (lf 9298113888429124780108) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250187) (lf 7748515298953851863062) (lf 16846250187) (lf 16846250187)) (lf 3473761)) (node (node (lf 96768366002312) (lf 7822347312344609701912) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972619) (lf 17248632906) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 16509747236) (lf 2023543) (lf 2023543)) (lf 878296495538143256))) (node (node (node (lf 1543626759) (lf 819749701120606252) (lf 1543626759) (lf 1543626759)) (node (lf 3825655849) (lf 9371783751342576058408) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 7305586270103599759372) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 135253084520516) (lf 1056893) (lf 1056893))) (node (node (lf 927828394321764490) (lf 1135017068199903304) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 466993) (lf 8043681236124437119030) (lf 466993) (lf 466993)) (node (lf 778321) (lf 882783599270068238) (lf 778321) (lf 778321)) (node (lf 3473719) (lf 9002956971651933814852) (lf 3473719) (lf 3473719))) (node (node (lf 120957017759884) (lf 6715317487938654404632) (lf 120957017759884) (lf 120957017759884)) (node (lf 1486230763086635018) (lf 9371927890719907987540) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8855504637150434525356) (lf 9076897045045469675542) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251)) (node (node (lf 1360121175480778766) (lf 6346436651858344083484) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 7583965257) (lf 141300801011786) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393833) (lf 1126007667169984548) (lf 66528440393833) (lf 66528440393833)) (lf 1116982327987077144))) (node (node (node (lf 110512261111941) (lf 1144021519279570988) (lf 110512261111941) (lf 110512261111941)) (node (lf 11585104751533025091634) (lf 9372080988917983051816) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122610245066955) (lf 111060070252556) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 129756465823826) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 981897979403911246) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 8043681238323460374586) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 82470351699990) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 8191210140627843072142) (lf 9371702677753190219800) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100344827939109294114947084) (lf 141303082745889) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161132188991568) (lf 14093533210) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3383707)) (node (node (lf 3288670225) (lf 7527091322972686172188) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 5534662808028219293704) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243499579) (lf 1099008059235991588) (lf 69827243499579) (lf 69827243499579)) (lf 927831143905607708))) (node (node (node (lf 13624254603) (lf 927848737836482614) (lf 13624254603) (lf 13624254603)) (node (lf 8389107757) (lf 9371846803936382615596) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9529671694) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 107759119401010) (lf 3473689) (lf 3473689))) (node (node (lf 10256777044239291965446) (lf 138549404860502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412634141899923931268) (lf 9150566947541339553850) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974919) (lf 115458787917846) (lf 974919) (lf 974919)) (lf 3162451)) (node (node (lf 100066833784994) (lf 9297978751853001097240) (lf 100066833784994) (lf 100066833784994)) (node (lf 8117504253868195217548) (lf 141304022384666) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867093) (lf 1126008766681628698) (lf 68727597867093) (lf 68727597867093)) (lf 900827137522073616)) (node (node (lf 466995) (lf 8043708243428550230044) (lf 466995) (lf 466995)) (node (lf 102762974726248130400632900) (lf 891787497707962376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072701) (lf 91266444836902) (lf 2072701) (lf 2072701)) (lf 878304192522305566))))) (node (node (node (node (node (lf 1138821) (lf 89620801568798) (lf 1138821) (lf 1138821)) (node (lf 958515) (lf 9371900838335818137628) (lf 958515) (lf 958515)) (node (lf 134704470319301) (lf 747672308289945608) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672121417788) (lf 7748515307749944885286) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 42334217707533) (lf 1080963977066709046) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992669) (lf 7822347323339725979692) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 882783596853886990) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 1062958370958917682) (lf 3293467) (lf 3293467))) (node (node (lf 819742003801809042) (lf 1144034163059310682) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 5839052807) (lf 9298276008120105762874) (lf 5839052807) (lf 5839052807)) (node (lf 8121032777) (lf 137449020801046) (lf 8121032777) (lf 8121032777)) (lf 3342675)) (node (node (lf 57727112241189) (lf 9297996766251510611992) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322848423588720623686) (lf 3355738145) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104933028083) (lf 882796790993436708) (lf 139104933028083) (lf 139104933028083)) (lf 89619862044688))) (node (node (node (lf 4630618117) (lf 954855490918711336) (lf 4630618117) (lf 4630618117)) (node (lf 105015642742935) (lf 7527046293573482151976) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 1098953083654127624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711704186634616894) (lf 13556596786) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1171471) (lf 918844286085726280) (lf 1171471) (lf 1171471)) (node (lf 12819325103) (lf 7822338317239982850094) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 129751902421006) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 137447141605426) (lf 3391789) (lf 3391789))) (node (node (lf 32437673615371) (lf 8043537100045640073232) (lf 32437673615371) (lf 32437673615371)) (node (lf 110514274869385) (lf 9372062994310682837068) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 891795196571336726) (lf 68726792233005) (lf 68726792233005)) (lf 3375473)) (node (node (lf 59926403915789) (lf 8043735262827291246616) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 17248993398) (lf 13893165199) (lf 13893165199)) (node (lf 69826975031351) (lf 115454224252964) (lf 69826975031351) (lf 69826975031351)) (lf 878304192119652376))) (node (node (node (lf 4765048839) (lf 918841537910636588) (lf 4765048839) (lf 4765048839)) (node (lf 991289) (lf 7822338313941447966760) (lf 991289) (lf 991289)) (node (lf 16711884953) (lf 76969169682444) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 129755660517446) (lf 2105593) (lf 2105593))) (node (node (lf 44531361898509) (lf 954875282128011340) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564849) (lf 9371873831031705026614) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 9224434964440348983310) (lf 1827033) (lf 1827033)) (node (lf 3375425) (lf 945864780378947654) (lf 3375425) (lf 3375425))) (node (node (lf 17044242358287) (lf 702645110525100056) (lf 17044242358287) (lf 17044242358287)) (node (lf 120410282221707) (lf 9150666044325327929434) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175161551) (lf 115454224138266) (lf 16175161551) (lf 16175161551)) (lf 3219847)) (node (node (lf 11745419407) (lf 6715389547731715719196) (lf 11745419407) (lf 11745419407)) (node (lf 16174948559) (lf 141303082745960) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554745) (lf 945866977925742628) (lf 136905775554745) (lf 136905775554745)) (lf 756694358065217564))) (node (node (node (lf 756688309946753156) (lf 954858789453594670) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 137451705696443) (lf 8855256905078282829868) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051474) (lf 1107962482066341900) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3408145) (lf 16375513192) (lf 3408145) (lf 3408145))) (node (node (lf 237573) (lf 116561319477332) (lf 237573) (lf 237573)) (node (lf 42336097181701) (lf 8043699252721969889338) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990851) (lf 7305658333195195957270) (lf 1990851) (lf 1990851)) (lf 3539273)) (node (node (lf 1319071) (lf 7527055291976643887128) (lf 1319071) (lf 1319071)) (node (lf 121509793849541) (lf 1157554856002420748) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177905) (lf 16778215450) (lf 16175177905) (lf 16175177905)) (lf 3539327)) (node (node (lf 11879702697) (lf 7600896313666168111132) (lf 11879702697) (lf 11879702697)) (node (lf 981901281160872082) (lf 82472499068936) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204713140411) (lf 108862791794726) (lf 140204713140411) (lf 140204713140411)) (lf 981874339434151964)))) (node (node (node (node (lf 1204363) (lf 1144003926154002462) (lf 1204363) (lf 1204363)) (node (lf 31339772796967) (lf 7822203200455068467230) (lf 31339772796967) (lf 31339772796967)) (node (lf 990910679573217476) (lf 747672311913824264) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139105067245757) (lf 891803992664358950) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 112709673787525) (lf 1144021519950659638) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564735) (lf 8043735273822407524396) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 91268994875406) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 111057654333490) (lf 3490077) (lf 3490077))) (node (node (lf 100066162565266) (lf 1144046257687216240) (lf 100066162565266) (lf 100066162565266)) (node (lf 1646665) (lf 9371900862525073948744) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 945838390623223830) (lf 62129453998121) (lf 62129453998121)) (lf 3473751)) (node (node (lf 89462576903014139050622984) (lf 8043681219631762702360) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027448523) (lf 135247849357345) (lf 14027448523) (lf 14027448523)) (node (lf 136905641205973) (lf 13153894436) (lf 136905641205973) (lf 136905641205973)) (lf 1134996725959720976))) (node (node (node (lf 9463472261) (lf 981891932425502760) (lf 9463472261) (lf 9463472261)) (node (lf 855785096552431766) (lf 6863008542915004121128) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901719) (lf 7748515291257270468616) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889951) (lf 16375513138) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 43433863667727) (lf 954873085252239432) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292319) (lf 9371900848231422787630) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 909805195020877838) (lf 14967070927) (lf 14967070927)) (node (lf 3227955) (lf 1108019656671526962) (lf 3227955) (lf 3227955))) (node (node (lf 10404224882845128286218) (lf 9371864802941729341456) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 936859236700815496) (lf 9371900865823608832078) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057823949) (lf 7748542320551616135190) (lf 132507057823949) (lf 132507057823949)) (lf 3506545)) (node (node (lf 103365905588364) (lf 1134990677303279640) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465229) (lf 1157554859760517188) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672183) (lf 135247849472036) (lf 140204444672183) (lf 140204444672183)) (lf 918841536568459288))) (node (node (node (lf 40134926016521) (lf 94568939438124) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639129) (lf 954855485751328808) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 1098955282677268492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 115462277578826) (lf 3227907) (lf 3227907))) (node (node (lf 82209907429036952849072136) (lf 981896882039767116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105533) (lf 981884780365398070) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 1107967979624284182) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 9076897071433748742214) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614550798358) (lf 6862900447727854010392) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8634058124478159274122) (lf 9372063002007264231514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114685647) (lf 91262820859930) (lf 17114685647) (lf 17114685647)) (lf 3391869)) (node (node (lf 3288719405) (lf 7822194192156302082076) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 141304022384744) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315284664) (lf 1098993765584617508) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 783715955829489692))) (node (node (node (lf 900812294652559497) (lf 1135002774548742190) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 499771) (lf 7822257251347178405932) (lf 499771) (lf 499771)) (node (lf 1810525) (lf 1107962482066784268) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 137454792163436) (lf 3522833) (lf 3522833))) (node (node (lf 30238650343447) (lf 1135023667417153620) (lf 30238650343447) (lf 30238650343447)) (node (lf 1459212463588810756) (lf 954865381355978810) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16443613413) (lf 8707610882799672016918) (lf 16443613413) (lf 16443613413)) (lf 3293515)) (node (node (lf 1368227) (lf 9297942723055982067736) (lf 1368227) (lf 1368227)) (node (lf 121509793849485) (lf 141296774479886) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846332147) (lf 137447141163034) (lf 16846332147) (lf 16846332147)) (lf 878288798419763216)) (node (node (lf 11879686289) (lf 9371846795140289593372) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 675614717875765256) (lf 1744981) (lf 1744981)) (node (lf 140204578791643) (lf 134151559610406) (lf 140204578791643) (lf 140204578791643)) (lf 1144003926019784732)))) (node (node (node (node (lf 1597587) (lf 878301994170105896) (lf 1597587) (lf 1597587)) (node (lf 65424633258023) (lf 8043618172535514284062) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854716100) (lf 107761266884616) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104664527037) (lf 9002956955159259398182) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95118293049477) (lf 927843788759089210) (lf 95118293049477) (lf 95118293049477)) (node (lf 8523341883) (lf 1144008871808516140) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 9002758783581515202574) (lf 16980353181) (lf 16980353181)) (node (lf 3473695) (lf 1126010965704917042) (lf 3473695) (lf 3473695))) (node (node (lf 119307280507017) (lf 1144052856904466556) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729259986953) (lf 9372081006510169096264) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1107967979624480790) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 101716168335497) (lf 8043699234030272217112) (lf 101716168335497) (lf 101716168335497)) (node (lf 122609439695047) (lf 2105394) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117027414004498644) (lf 852004) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 756694357796782104))) (node (node (node (lf 1543577607) (lf 1144006675268616232) (lf 1543577607) (lf 1543577607)) (node (lf 1107989974220062870) (lf 7379535391378320605224) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385241) (lf 1098953083654569992) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099733975230) (lf 115461874925636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 113810124955787) (lf 981894683016511560) (lf 113810124955787) (lf 113810124955787)) (node (lf 17114325151) (lf 837769592020877366) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 1107963581577969678) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 7748542345840383574084) (lf 3424565) (lf 3424565))) (node (node (lf 1946378253) (lf 5829873772398985314328) (lf 1946378253) (lf 1946378253)) (node (lf 1663051) (lf 1135023662652112980) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 9002956946363166375958) (lf 132507057627309) (lf 132507057627309)) (lf 3375481)) (node (node (lf 1062952877965025420) (lf 9372026936926361485336) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448841) (lf 141300532576326) (lf 5436448841) (lf 5436448841)) (node (lf 139654621749430) (lf 945863679390810148) (lf 139654621749430) (lf 139654621749430)) (lf 89620398915608))) (node (node (node (lf 92918464454789) (lf 1116987276527599660) (lf 92918464454789) (lf 92918464454789)) (node (lf 16711622809) (lf 9298140890235679752232) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 9395650572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 135253487173706) (lf 3326211) (lf 3326211))) (node (node (lf 7674638256168252850316) (lf 1135019269370642508) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105505) (lf 9372062982216054931510) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 891795194289356822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195205)) (node (node (lf 999887088878010510) (lf 6715371531134182948888) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 59928551710789) (lf 9372081028500401651824) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957100495022) (lf 13153894426) (lf 131957100495022) (lf 131957100495022)) (lf 3506557)) (node (node (lf 3288703017) (lf 6862972507520915324956) (lf 3288703017) (lf 3288703017)) (node (lf 8855378520966094717072) (lf 76974940848136) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827377979483) (lf 134148204068900) (lf 69827377979483) (lf 69827377979483)) (lf 900809546141335580))) (node (node (node (lf 5033287691) (lf 900827140072210486) (lf 5033287691) (lf 5033287691)) (node (lf 499741) (lf 7822320301741961707564) (lf 499741) (lf 499741)) (node (lf 6241869853) (lf 82472901722126) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 891820483057057842) (lf 3375385) (lf 3375385))) (node (node (lf 47830836371463) (lf 119859854393430) (lf 47830836371463) (lf 47830836371463)) (node (lf 117111478853765) (lf 981886979388653626) (lf 117111478853765) (lf 117111478853765)) (node (lf 974953) (lf 107762206408726) (lf 974953) (lf 974953)) (lf 3490125)) (node (node (lf 30239724216359) (lf 7822239225953552613400) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 17247830042) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315731) (lf 909835981346619418) (lf 16846315731) (lf 16846315731)) (lf 819744752043212816)) (node (node (lf 16174686353) (lf 8043699236229295472668) (lf 16174686353) (lf 16174686353)) (node (lf 7852433491) (lf 9127100424) (lf 7852433491) (lf 7852433491)) (node (lf 9372081034554964132026) (lf 891803990382493734) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 783715955963707422)))) (node (node (node (node (lf 2483101701) (lf 900827139132686376) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407757334) (lf 9298113863140357341214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 137448081276936) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872510601273245884) (lf 9003074048749571244070) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7527046280383705464964) (lf 981891933633462330) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243487) (lf 9372080991117006307372) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 108861181181966) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 1126015363751493682) (lf 3309861) (lf 3309861))) (node (node (lf 972878685320454280) (lf 6862891436130552741904) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 99135754527527676485877768) (lf 9371900864724097204300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 882787997316579350) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 101166412513416) (lf 927825091894034456) (lf 101166412513416) (lf 101166412513416)) (node (lf 122609439694991) (lf 17248698450) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511255) (lf 16778215460) (lf 69827109511255) (lf 69827109511255)) (lf 783715955561054232))) (node (node (node (lf 2617368583) (lf 837764099630121004) (lf 2617368583) (lf 2617368583)) (node (lf 3825655833) (lf 7822320299542938452008) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 675616916899020812) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 137452107808836) (lf 1056889) (lf 1056889))) (node (node (lf 927837190414786698) (lf 1135017070347386952) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 401441) (lf 9371846809433940754486) (lf 401441) (lf 401441)) (node (lf 1056863) (lf 9076680867865308987406) (lf 1056863) (lf 1056863)) (node (lf 3506487) (lf 9076743947946906239044) (lf 3506487) (lf 3506487))) (node (node (lf 120958896832669) (lf 6862891440528599253016) (lf 120958896832669) (lf 120958896832669)) (node (lf 1486237360156401674) (lf 9372026969911710318676) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9298240007368015970476) (lf 9224480004834669281302) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473785)) (node (node (lf 11879702695) (lf 7527028272577902870556) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 1157562556744679498) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950812216) (lf 108858631045156) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1134996726496591896))) (node (node (node (lf 92919001391241) (lf 819750800632234030) (lf 92919001391241) (lf 92919001391241)) (node (lf 11585104751533025091610) (lf 7527055302971760164908) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356819) (lf 129751768203276) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 134154512400466) (lf 3514795) (lf 3514795))) (node (node (lf 14094090387) (lf 1080977171206242382) (lf 14094090387) (lf 14094090387)) (node (lf 1663171) (lf 9371846811632964010042) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1098960780235407382) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 270367) (lf 7822194189957278826520) (lf 270367) (lf 270367)) (node (lf 100344827939109294114897932) (lf 141303619682337) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380161132188794928) (lf 851994) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3408255)) (node (node (lf 7583703081) (lf 7822239228152575868956) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 639585916293333000) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702428837122097210) (lf 1108015258624950308) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 954852741669879836))) (node (node (node (lf 13624270987) (lf 954863187500105782) (lf 13624270987) (lf 13624270987)) (node (lf 8389107741) (lf 7600977387255553949740) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 78068681228302) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 1098986069003108402) (lf 3490073) (lf 3490073))) (node (node (lf 87421443301523) (lf 138551552344150) (lf 87421443301523) (lf 87421443301523)) (node (lf 8412670170696942895236) (lf 9298140900131284402234) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974887) (lf 10067181590) (lf 974887) (lf 974887)) (lf 3195219)) (node (node (lf 100067236438178) (lf 9371765728147973521432) (lf 100067236438178) (lf 100067236438178)) (node (lf 8707854109071898132620) (lf 91268122460196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389599349) (lf 1062960569982205978) (lf 8389599349) (lf 8389599349)) (lf 918823943845543952)) (node (node (lf 4094058533) (lf 9371873816738053865500) (lf 4094058533) (lf 4094058533)) (node (lf 119311307530437) (lf 945830694041714696) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732084845) (lf 1062940778772709414) (lf 68727732084845) (lf 68727732084845)) (lf 900809546275553310))))) (node (node (node (node (node (lf 1204357) (lf 981874339568369694) (lf 1204357) (lf 1204357)) (node (lf 958501) (lf 9371927859933582409756) (lf 958501) (lf 958501)) (node (lf 134704738771141) (lf 7231871349203642138632) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792886373586534460) (lf 882796793409601574) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 42334217805837) (lf 1116992774085738550) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091053) (lf 927836087010312236) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 945833992576598030) (lf 16980353243) (lf 16980353243)) (node (lf 3326235) (lf 1098987168514752562) (lf 3326235) (lf 3326235))) (node (node (lf 86871620378770) (lf 1144034165206794330) (lf 86871620378770) (lf 86871620378770)) (node (lf 113263121064130) (lf 9372062984415078187066) (lf 113263121064130) (lf 113263121064130)) (node (lf 7047028777) (lf 882787994900512790) (lf 7047028777) (lf 7047028777)) (lf 3424597)) (node (node (lf 57727112241161) (lf 9371783742546483036184) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322848423588720623630) (lf 8657453092) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136905641320661) (lf 945847186716147748) (lf 136905641320661) (lf 136905641320661)) (lf 981874338628845584))) (node (node (node (lf 303109) (lf 954870334661230632) (lf 303109) (lf 303109)) (node (lf 135802505322663) (lf 8043555127638289121320) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1107960283043086344) (lf 1777753) (lf 1777753)) (node (lf 14093889002893577273406) (lf 14093533234) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 25840603766799) (lf 918844288233209928) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325087) (lf 954858784286212142) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 135249460641806) (lf 8523604047) (lf 8523604047)) (node (lf 3457327) (lf 1099008059235991602) (lf 3457327) (lf 3457327))) (node (node (lf 50029859659787) (lf 9371720687753653223440) (lf 50029859659787) (lf 50029859659787)) (node (lf 114912455614601) (lf 9372081008709192351820) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091627) (lf 9002902903167637831702) (lf 139104396091627) (lf 139104396091627)) (lf 3408241)) (node (node (lf 90673421238059478307602444) (lf 9298113859841822457880) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972559) (lf 17249026170) (lf 14966972559) (lf 14966972559)) (node (lf 7986667575) (lf 6979731492) (lf 7986667575) (lf 7986667575)) (lf 900809545872900120))) (node (node (node (lf 1122313) (lf 927836092177694764) (lf 1122313) (lf 1122313)) (node (lf 8120639529) (lf 918826688732299304) (lf 8120639529) (lf 8120639529)) (node (lf 1117012018828214424) (lf 909804095509135372) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 2105585) (lf 134153707094086) (lf 2105585) (lf 2105585))) (node (node (lf 82208726765350394861289480) (lf 954875284275494988) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2105535) (lf 954863182332723254) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 747680004065935382) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 9076743949046417866822) (lf 3408193) (lf 3408193))) (node (node (lf 52228882915343) (lf 8043483061248158040088) (lf 52228882915343) (lf 52228882915343)) (node (lf 8634058124478226456770) (lf 9298239996915272777818) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17114734799) (lf 134148203511834) (lf 17114734799) (lf 17114734799)) (lf 3244411)) (node (node (lf 12819226767) (lf 6862963500321660567580) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 141303619682408) (lf 14027448465) (lf 14027448465)) (node (lf 136905775325369) (lf 1098989367538040868) (lf 136905775325369) (lf 136905775325369)) (lf 878294296783290396))) (node (node (node (lf 900803498022609028) (lf 95668451065902) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16778756283) (lf 9371765739143089799212) (lf 16778756283) (lf 16778756283)) (node (lf 1126021967399051466) (lf 7453367388276404027404) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3440913) (lf 16509747304) (lf 3440913) (lf 3440913))) (node (node (lf 696349) (lf 981901277938794580) (lf 696349) (lf 696349)) (node (lf 46734143692805) (lf 9298077849736501100602) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990819) (lf 7453232285785140805654) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 1319069) (lf 7822203197156533583896) (lf 1319069) (lf 1319069)) (node (lf 130305886871749) (lf 1157559254048997388) (lf 130305886871749) (lf 130305886871749)) (node (lf 16174948529) (lf 108856349179930) (lf 16174948529) (lf 16174948529)) (lf 734170311808974864)) (node (node (lf 11879702673) (lf 7822257242551085383708) (lf 11879702673) (lf 11879702673)) (node (lf 1089987672217763986) (lf 675614714251886600) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139105067229403) (lf 111061815083046) (lf 139105067229403) (lf 139105067229403)) (lf 981891931620196380)))) (node (node (node (node (lf 1335435) (lf 774711505823563816) (lf 1335435) (lf 1335435)) (node (lf 34638307680295) (lf 7379517371482252951582) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716114) (lf 9002758780282980319240) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067180253) (lf 9076689888258703278118) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 95118293082253) (lf 900822190994817082) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228341815) (lf 9298113870836938735660) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 747675606824828942) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 1062960569982206002) (lf 3359007) (lf 3359007))) (node (node (lf 1253401) (lf 1144046259834699888) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 9298140907827865796680) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 82470351814678) (lf 66527500509225) (lf 66527500509225)) (lf 3490135)) (node (node (lf 89464347826474012186542088) (lf 9298059816646293913624) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 114912858300559) (lf 1157533967026012198) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513108) (lf 13288128548) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1144003925214478352))) (node (node (node (lf 13221568645) (lf 1080956280485314600) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974287311014) (lf 7379517376979811090472) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401625) (lf 882780300735184904) (lf 5973401625) (lf 5973401625)) (node (lf 17114816735) (lf 16509747250) (lf 17114816735) (lf 17114816735))) (node (node (lf 96217938927759) (lf 109962102227016) (lf 96217938927759) (lf 96217938927759)) (node (lf 17114325175) (lf 9298140893534214635566) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 78072305303566) (lf 17114587355) (lf 17114587355)) (node (lf 3277107) (lf 1126034055449444402) (lf 3277107) (lf 3277107))) (node (node (lf 10404369013426366930954) (lf 954842291611795472) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 972888033719779464) (lf 9372026966613175435342) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823917) (lf 909809595080851478) (lf 132507057823917) (lf 132507057823917)) (lf 3539313)) (node (node (lf 129754989985965) (lf 1143997876692238360) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465225) (lf 1098986069003108385) (lf 5436465225) (lf 5436465225)) (node (lf 139654621749490) (lf 137447141163044) (lf 139654621749490) (lf 139654621749490)) (lf 927831143637172248))) (node (node (node (lf 40134926082057) (lf 981879287706239020) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622839) (lf 8043735271623384268840) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 1107962482066227212) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260675) (lf 13556842570) (lf 3260675) (lf 3260675))) (node (node (lf 82209907429036952849055752) (lf 1080976071694614604) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515697) (lf 1144014369366655030) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 747680004066017302) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 9076897078030818508882) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550765582) (lf 7822131139562495524888) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 17114456239) (lf 945847186716147738) (lf 17114456239) (lf 17114456239)) (lf 3416479)) (node (node (lf 3288719401) (lf 774704903586414620) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 1157559260491448428) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315055288) (lf 1108000964973576228) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 819744752848519196))) (node (node (node (lf 1812045835) (lf 1144009973803499566) (lf 1812045835) (lf 1812045835)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 9076861010750892507148) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 135256305746036) (lf 3211543) (lf 3211543))) (node (node (lf 47830836387863) (lf 1144030864524427348) (lf 47830836387863) (lf 47830836387863)) (node (lf 1459212463857246212) (lf 8043735281518988918842) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15906676933) (lf 9002758787979561713686) (lf 15906676933) (lf 15906676933)) (lf 3342667)) (node (node (lf 3020234789) (lf 6863008534118911098904) (lf 3020234789) (lf 3020234789)) (node (lf 130305886871693) (lf 10067386390) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662547) (lf 909834881834975258) (lf 16443662547) (lf 16443662547)) (lf 756694357259911184)) (node (node (lf 16174686381) (lf 7600977378459460927516) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369477) (lf 9002686722688942260232) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578660539) (lf 135251071254566) (lf 140204578660539) (lf 140204578660539)) (lf 1144021518205829148)))) (node (node (node (node (lf 873787397950750852) (lf 837761900606865448) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 65424633258007) (lf 9150422816960100646942) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 108860778528776) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131196) (lf 9076743931454231822374) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 112711552966797) (lf 954865386523361338) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309039) (lf 9298140892434703007788) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 9224119712466432475150) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 115455700910130) (lf 3490079) (lf 3490079))) (node (node (lf 119309428007063) (lf 7822104113566684741648) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729796874309) (lf 954875276960628812) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056427) (lf 1125982378402398230) (lf 2056427) (lf 2056427)) (lf 3408225)) (node (node (lf 828759099802173576) (lf 9298077831044803428376) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893198023) (lf 17248583748) (lf 13893198023) (lf 13893198023)) (node (lf 1135041812513980628) (lf 15838576676) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 878294296514854936))) (node (node (node (lf 2617319431) (lf 1144021519011135528) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 8043618178033072422952) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 1107960283043528712) (lf 8120901705) (lf 8120901705)) (node (lf 2105473) (lf 13154189380) (lf 2105473) (lf 2105473))) (node (node (lf 113811198828687) (lf 1080973872671359048) (lf 113811198828687) (lf 113811198828687)) (node (lf 516129) (lf 7822320307239519846454) (lf 516129) (lf 516129)) (node (lf 17114587295) (lf 1125977980355887118) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 9224281871739832057924) (lf 3359031) (lf 3359031))) (node (node (lf 4093878299) (lf 6198808653873847435288) (lf 4093878299) (lf 4093878299)) (node (lf 50033081294923) (lf 1144030862041071700) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298240007368016167116) (lf 9076743922658138800150) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408249)) (node (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1098987168514752545) (lf 7583965261) (lf 7583965261)) (node (lf 139654554599606) (lf 107759119400996) (lf 139654554599606) (lf 139654554599606)) (lf 981874339165716504))) (node (node (node (lf 92919001325701) (lf 1135001675037114412) (lf 92919001325701) (lf 92919001325701)) (node (lf 1531963) (lf 9371927866530652176424) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 107761535320076) (lf 121510733439179) (lf 121510733439179)) (node (lf 3416479) (lf 137452510462026) (lf 3416479) (lf 3416479))) (node (node (lf 7674638256168252850312) (lf 954876381639639118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9445588753034933305504) (lf 9372080996614564446262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925349) (lf 909809593067274262) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 999903581619609750) (lf 7822176175558769311768) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 42336231399437) (lf 9372081032898448162936) (lf 42336231399437) (lf 42336231399437)) (node (lf 139653681889454) (lf 13288128538) (lf 139653681889454) (lf 139653681889454)) (lf 3539325)) (node (node (lf 3288702993) (lf 6863008536317934354460) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 8707493781512778776584) (lf 1728595) (lf 1728595)) (node (lf 69827377979451) (lf 135247849914404) (lf 69827377979451) (lf 69827377979451)) (lf 918823944650850332))) (node (node (node (lf 5033385995) (lf 918834390481076278) (lf 5033385995) (lf 5033385995)) (node (lf 1024061) (lf 900814489246040108) (lf 1024061) (lf 1024061)) (node (lf 6241820749) (lf 675618012786769934) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 909834881834975282) (lf 3408153) (lf 3408153))) (node (node (lf 47832447049751) (lf 131952334995542) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412670172896167502018) (lf 1144016568389910586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 860231) (lf 108861718052886) (lf 860231) (lf 860231)) (lf 3359055)) (node (node (lf 100617059377319) (lf 819738700836945944) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629901) (lf 141303619682330) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126035163149394130) (lf 945864778902454298) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 837759150552727568)) (node (node (lf 3959873587) (lf 9298077833243826683932) (lf 3959873587) (lf 3959873587)) (node (lf 64327672045637) (lf 74770146426888) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 909818389160411174) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819744752982736926)))) (node (node (node (node (lf 4630585349) (lf 918826693899681832) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 9371900839435329765406) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 882780298319118344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 9224434977634488516646) (lf 2089087) (lf 2089087))) (node (node (lf 7527046286980976582794) (lf 1080966176089964602) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8523341871) (lf 7822257252446690033710) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 111060204470286) (lf 6376087583) (lf 6376087583)) (node (lf 3424553) (lf 129749620686898) (lf 3424553) (lf 3424553))) (node (node (lf 32437673631771) (lf 7822122127965194256400) (lf 32437673631771) (lf 32437673631771)) (node (lf 99135754527527676485861384) (lf 9298140910026889052236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930637) (lf 9002893895968383074326) (lf 68727060930637) (lf 68727060930637)) (lf 3514795)) (node (node (lf 828759099802173576) (lf 9298086838244058185752) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893197967) (lf 2105448) (lf 13893197967) (lf 13893197967)) (node (lf 69827109511223) (lf 107756703334436) (lf 69827109511223) (lf 69827109511223)) (lf 819744752580083736))) (node (node (node (lf 4764852231) (lf 900814494413422636) (lf 4764852231) (lf 4764852231)) (node (lf 8120639543) (lf 8043681228427855724584) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 9395453964) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 111063962566726) (lf 1056881) (lf 1056881))) (node (node (lf 927837191354310794) (lf 1144024267454660680) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 96718788214909369626001440) (lf 7822338321638029361206) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778273) (lf 9224254820455253835790) (lf 778273) (lf 778273)) (node (lf 3522871) (lf 9224317900536851087428) (lf 3522871) (lf 3522871))) (node (node (lf 990895282853224588) (lf 7379400274593406222360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1486237360290619402) (lf 9372081013107238862932) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9298226494919463764140) (lf 294938) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506553)) (node (node (lf 11879702671) (lf 7600815248872875294748) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 141301337882706) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445145505848) (lf 1062958370958917668) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1144003925751349272))) (node (node (node (lf 110511187435657) (lf 837765199141748782) (lf 110511187435657) (lf 110511187435657)) (node (lf 12752224443) (lf 7379517379178834346028) (lf 12752224443) (lf 12752224443)) (node (lf 138003676356811) (lf 135249326424076) (lf 138003676356811) (lf 138003676356811)) (node (lf 3547567) (lf 135254024044626) (lf 3547567) (lf 3547567))) (node (node (lf 237593) (lf 1135020366734786638) (lf 237593) (lf 237593)) (node (lf 1728707) (lf 7600977394952135344186) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1107967979624366102) (lf 1990891) (lf 1990891)) (lf 3424585)) (node (node (lf 270365) (lf 774702704563159064) (lf 270365) (lf 270365)) (node (lf 114912724082885) (lf 141296371826696) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161131920359472) (lf 15838576666) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3441023)) (node (node (lf 7583703057) (lf 9371765730346996776988) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 6124958618387998687240) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936633724986) (lf 1126034055449444388) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 954870333855924252))) (node (node (node (lf 1155085) (lf 100066497577014) (lf 1155085) (lf 1155085)) (node (lf 12685107373) (lf 7822338316140471222316) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 747675606019506190) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 1107993268392067122) (lf 3522841) (lf 3522841))) (node (node (lf 100615582834835) (lf 139648916504662) (lf 100615582834835) (lf 100615582834835)) (node (lf 8412670172895966150788) (lf 9371927876426256826426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 581671) (lf 129752439291926) (lf 581671) (lf 581671)) (lf 3227987)) (node (node (lf 1384489) (lf 7822257240352062128152) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 294945) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121131093) (lf 1126029657402867738) (lf 8121131093) (lf 8121131093)) (lf 918841536031588368)) (node (node (lf 499763) (lf 954848888681562140) (lf 499763) (lf 499763)) (node (lf 134704738771155) (lf 74773770305544) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732084829) (lf 1098969576328544294) (lf 68727732084829) (lf 68727732084829)) (lf 927831144039825438))))))
set_option maxRecDepth 524288 in
private def p23710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x299c2908bc48de30bf42788bc68953190456584cd09a60aec320864315ae191c569817d157a12a4560837f00fe191456a8509178a14845338093012e24a44ef82450e7112a628f82e3175905f67b282e1057619043238ad30c862b5c7b18ac10a3e2d6c1db847d159e011c3228ad5111618dc16982d1178a142c519819f02fa2f2c03f835d14261bc432b87170e4e1304254892903be1572254c64109a60b5416980d7016602bc2544bcb8c823d8c5608acf008e134c16a82d301b22f2c4944f65959e011c26884d306653d8e320864715a63d8c5198acf008e190c56b84d105aa0b447b2852114ce2efc49480491ed93d96320864515aa191c5698f631466142c7b44a13959e011c320864515aa134416a82d108723db2345c6430c822b5c13e84810c8e2b4c1df81df02c6191456a863705aa1a2a39cc6430c822b5c13e84810c8e2b4c1df81df02c6191456a863705aa15ec219868b8b821cdc39c86570cb21a2c33387190272032c2608147014a3d2c5094f63959e011c5bbc2d305a20682567c6410c8a2b543238ad305a60b44567850b14662ddc0d04bcb8c82191c569864315ae147c15d84cd05aa0b345b2808317952dde320864715a6191456a8acf0a1628cc030892900c625f47b38f65099a0b541668b771ec63dac533808117953dae15d82d3059a06d27b1c6430c822b5c15d864715a60b4c1668b650a4206d45334b778c82191c56983bf0c8a2b5421c8161099a0b54166807f019e199c33486590cb619e4365871b0226052409e89de829303ac321864115ae18dc26482d5058e120413e84c1057e05240ab8a12959f0aec320864515aa191c569864315ae134c2668f690a42147c5338ac11ede3dac7b1837f00fe024c04b892913be058c0ef848104fa2b4433286570d1604e45bb842d159d3dbe320864515aa134416a82d104923d9c7b6c11d12f93dae5af86410c8a2b5456584330c862b5c2bd86370b821ce432c86670c8e2b4c7b4851f1582148453382bb05a60b347b281b515a301fc049892902c62b427b4c2bb17893d9e12382491466018c4be4f6583ba077c519806112513d8e15d86410c8e2b4c3218ad705e23d86560851f17892dde15d86410c8a2b543238ad30c862b5c31b84d309a2133416a82cd082a04f42bc89df0b823d7c09a87390a42147c32c8a671582199c1bf80931252077c568c3bf019d0aee320864515aa190c56b84d1099a2b4415d84ef09da2f1c2bd841515950aee28886410c8a2b54323864309a2133429b8b77057610cc21b8acb157a0bc42064f2584ee181a15dcb770c8e190c28885370a72190426682d5059a3d8415d8f2513bd0aee568851d0c82191456a864715a6190c56b863709a20b54168848104fa181c7af874d0576091c1248657146625f4393811d0ac2018c1dd8abc9ec319043228ad50c862b5c26884cd0af215ec2078aca9ebf09f424085c10c0e1cdc7aec74f0e992efe26982d505a6024c06c4bbb8d3a1b6e38986da96ef190c28886410c8a2b5456b888b111a2ddc2be8ba296ef15bc2754ad18c82191456a86470a022b4a562cbbb179a190426684c908c22efc2258ad089532b142548a1296cf190416684cd05aa05044ef8b67026a2dda5e5c13f13bd17d628b85f484c70b341638bcb04c53d6e03a833a9eb30f7c380c0030e021c8c3274f5789a61344018802d06653d5632084b309a93d4e244813e9ea30a9c0ac4f4f8c7a10b424c84c09e9b3ca43644f4b858e13240ac4f4982ee07227a2c4c11e8a18927a3c4c11e063d1678d87148eb319843ac8f029e873c747824f418eb21d6c3a54f3f85023cf60b3813c9e77059c14082a305ad3c7e1398f1e9e733ccc2314ed9859e0b0c76c4f378ada13aa796c2d9078612b479b8f2d09aa0d0421d82fe9e27191c78945698c8e15a279bc483090a0bfa79ac5711e151b1e36382be9e5b0f0c79684d49e670f941f3857508cd3cc616c82fc9e3b3c7415f4f2f82da065a0aac16502a93cb619183a89e57197c3904f2185363c82794c6590e713c9e260868b0e9e1c5a352c74f0d493c9604b813e8e3b197438e84c09e4713141d446f58e3e1bd2790c2390b4a3c7e15f8f031e3b1b1478dc75b0eb13c661a084629e2f065c78ac16d02f937466e8844d1b911cce22085ce8d031ccc3404f13879e15a2788c5130a7d1ad639d86b49deb15c4275415382ca054a337c3df1dea19ba787c4ef09d53c3637486fe8c5318e425186289e17145c2754f098c5616da183c2db060d3c1e31585170aa13c1631c84a70c513c0e31c86289e0318fc2af8eff857e1ca439586ca9dfb1bfc3a3c7330e8d3bee27c8e288e131d6c38446f78eb61bda185c2db061519c639186709dd70b4c166803103693ba6774833e8c9b19340014ee79dce1a02329c0791dd5194600186530ca12f2e322864117963be62b885ae979713f427c8bca9def00bc00b4ef58e8a1bf2374c7330dd13bce36986fa9de301bc09a812e8e071c4c3814eef8e461c02776c3df03f21c0c38986b09dd700c400b4743842a07e234dc7430d351abe39186ae9dd3000c3748ee78e661932772c02b02e13b8677082ea8ddb1c4c3764ee386aa0cf2770c6e70da71d0c3694edf8c8a19042d74edd80061a6c3a186489db701e400b4ed982da072276bc3bb03ba14342af4ed585a60b44769c1770331) (q (ReplayFast.packedGroup 6 0x282c3228b5700b21a4458a8509171605bc06f8a5b00ba26da348c6430c8219145ab805900c2296c285868f82de2e2a0dac1a30c8619043228b5700b22c9c37080a30a462f14284850b162a018452d413589e2190c32082d5099a0b340da813502822a74593808b010e282a254c6430c8219145ab805905a60b447ab8ac1005a2c544db81a109511a36070813d1415199658a8509173d022e32386430116016a1bfc2db005e0c9417d413589a613341bd837f0a2a04d232fc56b09d5195e192806a8ac30b34163825e8a7b13c427541b585a60b3427681b48a730b6c06d856f07d50d0e5b98ba704b22e520a5c6430c821334264846708c6144c2ba85f2827f197c34c41358c8e190c276853882673bfc2b040ff80b219143208b070a1628ea07ec2591dd903160628923010e249a062c083010a274a02cc6470c82133416a82cd01fa016409f8a08811714f40998b6480b3016407586470c82134416a82d10116046c4da408b8c82191c16384c900b203ac16a8157144203bc5a040598c8619043238b550902016432b86370c8a2d4c3a6808b0a3a2232045c0fd16c22e84320864701fa0b3416981b5153606945c140598c82191c3228b5300b210b45a040598c82191c3228b5301be26d4122864316aa15f439b866502be2434487863709a20b5416885bd0b82039c08e811b167a011c02c80ff002e022c0628931029604d4067414b81fa191c32083b9077a016c58982f1068504d607e86470c820b4c16681d7035a2a6a062c05d00be1662045c2d505a21904323864516a6037c4da84d1023609143218b550afa18dc39b85bd026a2d0438b86910c8619043238b550902057c07e864516a618dc26982d505a61684045810114421294260814b014a031406a893081ff1904322864716a603fc5a085a10115016602c80570b311a2639586a08cf30afc08986c90ccf1cec33c45b58d920afa07ec6410c8e03f44da84cd05aa0b3406f813d1411098e7a682be827319e439d866681fb296409c80eb0c8e19043218b550c8a2d4c31b80fd157a03fc5108a091682022c2da842d0b4208fc14c8b79023e15f458185bd04c61d0410e86618cbe1afa09ccac114b203ac03f86470c82243448782d5059a0b1c00b8079157a3d2c5048a21158a2d04252875b027119760e485528273190c320864716aa09f4240815f0c6e0b3416381390d121a34330865d0d1e1d540a686030526174c1328b028eb7047c12f8b028d6f1d6c35b4ac58c82191c3218b550c8a15f45a94ac189a20b54168802d02392af626682d5059a04f252cc2d505a2134408d43459e4e04e21a1c6470c82134c26682d505a60b341bd834500fa0d0c5a480d5027e3d2c597893114122884054812116d1292e38f867c948301f400b4a338c8e19040e28552911b15f479245998c8e19042cc85091119166632386410b322c4a334c4c10cf21cec38c465b8cb619a2509c75b0d1d277e2888552925b1914320856b0b5d15060b681988267191c3218641026615045aa492985762a72446c50f14b112a652d8509095116662858a408a83148c54e41338c8e190409944a9809e2d7a099c51f0a4a2a6a02dc4a9057612a43208645164a190c59386471646133416a82d305a20b345418521178a14242858b0914960684023806100b624b409989f9027e191c3208b23125a0efc2548643164e2a0c2908b5b04f6076431b807f013a1664067807b0cca150432b874d0c011ce62858b9e8de3191432184d1099a16440a4856f08191b8626982d505a6028c050807901ad164e1078f008953164c3218647095214f2345cbbb02e1164e32186470a3a19043228b25164e2c8c31b84cd05aa0b3403f8593008e166413b8659178e2d74284850b1612292c030892d03be0efc06786650cae1d343038481027a27e232cc6470c8a190c276859109be14da2ccc6450c822c94321857d164d164e3228641164a190c593857d0c86191c3228641164a2c8c16982d10342292c2858bc709da14dc28985150a822f322bdc65b0e5115062e986410c862c9c26684c9059a0b1c132846715d21764590453d8a82135c29e44a985a60b340d642bb85a60b340d741338266068c290808101462d920bec5c1063e1cf439586e08293166426c8592811719043238ad30c8a2b543218ad70116299c290857b057615f45e7408b8c82191c569864515aa05f455e85090576190c56b8f610c82191456a808b12fa09240b0817d157a10dc3238ad3077612a47b580970126277c49481df15a2199c33486590cb619e4365871b0292044a254c641011625f40be8abd008e012c5df8928811719043238ad30c862b5c2bd82bb0de22f3c28f8ac10d1612a4445888d09a2133416a82d1082a103c08d8eeb01b6005c0458b668de319043228ad50c8615f456b468b8c82191c569864515aa05f455e85090576190c39c8ad68af715e4320864715a6191456a817d157a142421b82bb0c862b5c26984cd178a148428f8a67158215ec1bf807f0126025c49489df048a1a2a2bdc6410c8e2b4c3218ad70576191456a817d157a14245e2851f158212a420284f10af60da4562856d0b2115ee320864715a6191456a817d157a142426682d5059a2d8c0a089df026a2dd2254c6410c8e2b4c3228ad502fa2af428482bb0c862b5c4468acb0af612a43788eeb0e73) (ReplayFast.packedGroup 6 0x5e237cc30d07020c1a379c02302e114f616c856d0a791bc638e87628dcb07e435986ee8dc70e0419f46e1889a0f7a168c2d905a11b7e31d8f5e8da30b7c79943e18c7e0f8209ec3b50279195e017865685ab11dc16a431b8c760c6a2e0c63d0b8116fe31e85be8c4b18e431246278c72189a310c6390c41188e31c8622818f058c06340c982c603222dec63d0b79180631d86008197058c065455b8c7e156a089c1610225180e31d86028c0f18ec30346058c7618122aec63f0ab91aa636886a88d871c7c38746978e3e1a5a32ac6c30ca91ace36186b28d0f1b0c34346858e261a12339c7130ce51b3e39586f88d9b1cac37946a78e561a9a365c73b0e151b2639d87068d8b1cec36f46b98e761ae2360c74f0e211afe3a786c08d071c8c34141e18e8a0782331c7450cc5130638d84c08d571c6426046a38e2e1302350c71509810afe36682be8c931b2c15f41e18d560782001c6490005195632a80028c97192c001465385b2194a0a6c15d029903360b180cc829f05740a7455f8c8a1cca197c6430abd05ae0b5832e87ef05ac1fb42f985b20be2096c277025905260b1814882cf059c7a9416582ca3d4206cc16b01b1035e0b580d685f70b6417d40d582d6035209dc16702750d2616e834882b705940ad415782ca055a17fc2d905fd0f9e16f83e687cb0b7c1f243e385be0f8a1f5c63f1dad0bde16c82f686130b6c18443e985be0fa21a6c2df07d50d1e16e834682d30b741a6411d82d2047208cc1690231046e0b4811a82f305b40bc434b85ba0d2a30ec6430c39174632285d082f705b40bd45cf8c8a173a2e6c6450b99172e32285ca82b305940ac46358c8218d230dc6430c35186632186188c2f190c30b469f857e1b2434cc73b0d3d1a4615f84c11e561b3a347c6c5057d1a3615f86d10d9d1a2e1d2830a8cff036c118467d805e0cc2327c64f000504d63218641026919ee37c872b0e1919b639187488cd719143208059169a142c52b46658c8e190c02c8b470bae2be232cc07708a20cfa2ecc5db0bb2022a31bc64300b62b9c2ea8ae48b3329bc2eb8a96865f07b406a432d865a133c197455f8512186a268c3c9090a1352254c63f0abd0fde1e880d487c3074c2ae414182ce050218dc27d0c090bf6509867485f313bc17d42f58a22155a16ac2e3076a0d7215dc1290bb207dc6b6413d88620b8c18d412d8c7611e42c086068187000c773812c8117030c04583f7174504d62b885f28187190c320864516ae016416a84d309a21334166813d01862cfc09a85090a162c5452d833100c61a344db40c3826a0be409e80c3014a022c32186410c8a2d5c489891500b2134c26884cd0a12142c58a8a5b06620bc417a8061008e0aec593801712660edc0b180cd0cda1b44390840f07c22d0c5a784711e9d0be609e80c30c8619043228b5700b2134c2688079173e14242858b1514b612a419842d185f20bf4277837c827b04f419286430c8219145ab805905a60b440d0873914b50c7e34582ec818704f4061808b0c8619043228b5700b2134426682d305a204d42858a5b03420c940318415032326dc0718b3e827b190c320864516ae199402c413581162f1c1038b8a819f15cc76f40c389a604f42688331019e190432184d305a60b5409e80d7126619145ab8059162a14245b68b5f01862d8a067c6430c822af4505807f09a60b4c16a813d01ae24cc3228b5700b21344168811d136e04d417080cf06622c52067c439077e077c0b185090096033c18f81478cda1b4437241358c82190c16a82d109a204744db808b099a105409a413d8c8619043228b5700b20b5426682cd028e14242858b1514b6018c4db813d0c8619040c844a980c626dc321864105aa133416681410323037c5054147828e0aec02c86430c8218dc16a84d309a21324169832b0322157c1df83b1076e24cc5988b2701aa0da41d44191828e022c5e382bb008e190c320864516ae1ca4397872b0da21a8c25489b700c6296c1238207032112a633d873d16b22ed432186410c8a2d5c31b8249087216fc089841d16850aee02c86430c8207740ef8a5b00c224ca0a3c0470116190c320864516ae016431b8b15077610dc0a389b7178e0aec18f86e30e3e1cb42af8ed703be296c02e89328577022c321864109a2133417083f905750fde04586430c8219145ab84d1099a10542bf8b3e828f190c320864516ae18dc1248b15086e011c25480eb02c2044c02c83bb0cfe1b4439082d509920b1c1fb84c1028e0564511414796da051c5ba43f780b2190c3208b150776011c3228b57086e03ac0b08249022619fc36886e5063e0b8431b867d0e3e1cfc2e0808b09a213341fb82ba8953190c32084c9058e0b540ad8a2316da2dc40a28b748577105459f41b58e5a05f638f866a8293077c1df80ca81170b5426682cd027a022a09ac0e1167d022e3218641141604d42bc864516ae016431b82d509a20b4412286f102920b8406f89b7023a011c0be8b1505e21964045417d8776142421b817c811704d437882d505a2134408e802f0c8619140a4864114160bc402f8b271266020c15d80a3011504d6321864109da24a427882d5099a0b340da813d026906d632186410c8a2d5c26984d105a60b440d0833314b616643474135826a12a40d184ed09e2134c26681b506f201ec04c86430c82))) (q (ReplayFast.packedGroup 6 0x1204303413383be0efc0994b8b8a2217625c1c21510e12dee03d834a96f318ac2fc4b778ae60d325a4c39f16912dd60ef855c85a712ac16947158e2a17025b9c68f0d6e086a5b8c6ab0d96108a5b6c65b0c912da62448f3c96cf0fd41f98db8946728cc37f4b65887e04725b1cba904062e32493c0d5124e035a5b0c1ed01b110260398654880f101c204826896bf0d9c1a54b5d84562bf25adc30907860c2a2ecc56b0bb12d6614381e303592d5e2b885130bf12d561a583c102d12d4e377833e96a306c442146d985da1b645a6ceef16950dce25b8634806300c41b94b4b87e60f725a4c51902d12d1e0168eda968b112c5a1c3dd1dfa1772379c1a50de52d0620c82131dd906ce2b48554836306c416581b2967b077c1df84a88273092421c8113027203321a9c0a7053a053a1a8c35106a61aaa598c43b06112cbe1ed8b279de60bb2592c6090be52c8e28c839f069108961128f1496430f4406b4b15856a12dc0ac4b13890e186a588c57d1a252c3e25785ef0c692c261578634960b15442ab8b0383d215a2580c44b0e55124e249814095fb071478a4af99d060c4c73d4ae784a60682029c11100a52b96256834c8d3f1a7c0c64adb849e2b042e885ab0bb11b5e36b86e91eb52b161b2832304d1295625a84b70aad07ae0f5827f04cd277e1778ef307b91d3631585ae8e23154c2ab871102f11cc615386658962055a18fc02b063d191e1428f3c8c8b154405985528c87093c2e845618a421582320c0db0ae60f9a31bc2530ba117f614782390d8d1666080811a8ac307642ae450386ce2b12280c44504aa047226ac4430211134e222811a89a311142e8445986ea1d3202cc05908b1133602c84d08993016479642d780b23cea134c05909a9099e02c82d680b7099c160826880b3016c02c84df15ca2be202cc05b05ba016432386410a32154c275816d16050c963818730863b20cc4178521101d0bce25582a11e890b4e1508626859b12ac1508690858f3c6c313405b95f2016426684c900b60b1c4ef8462858f190c32082cd058e097c2fa414b89c6139c12f85f280b7016c5d3413581a2019a07fc249087216fc07ec4a9019f15ec39e405b80b6033c5848b9e80b72e7c09a8ba100b2052c26685d3099211845cd8af9026a134c5ce844b161e03fc3328adb01fa147c02d8379064a2dda07ec6470c8a190c169405981fa01645cd42d3969614045a3405980b203f426684c9059a0b1c18e8b73174e119c13284510cca016c1798adb0a062e7a02dc64300b62c7c2eb863680b304d45d080fd0c8e190c26684c905a60b34163835500b22e5c27881af17460c745d385fd08ce09945b98451168e148c2cc431d8c82190c26b84d90ac217ca0a3c147063928e622683dc85e703f409a84d3099a0bcc1bc4a338dd2197603b833e81fb136426b8ae517323b7c27d8ba48117113c07e405980b2147c04545b180fa02fa0a5c6470c82134c264814b0b62145c2a883a9146613dc27c8b8e8b63052c2d884f71771052e2d8865d1472033c0a54a398b6219745e184cd099211845de85050c8e19142818b45089a2dea32ec65d0ae22c224efc5750cbb0b6c28b865d125b05b4275465d8c8e190428b85510c8e190416982c7074a145c32e45b18ba6140c02c85b10baa14143238645099a13242338b448b63140c32386450c8616c21a2c15f04f2021c1a245b18a0a2d421a1c02b05dd052e51c8bcc826b2e7c5738b9b161214442b0813513be052c1a185b1174e3b5407f45b18ac204d449686450c8216c42b98ba717462e74322864308962bec2be8afc86872c242888561026a0d0a0a5c56115ce052a51cc4f517a519ae0158ee08bb313b427540ff947203fc2ec866a9473191c322864314aa17642ea8b01160a142c51c4a558c861994588850b14aa175c51b4b118c8a190c5a585d715f52c3e16682c704c92c2627a8ba4960f14442754adb8c86190456d8b110bae2c3a581c6470c820b4c16381c9073e1542573cae715f32e6427b8b9e95cf1454572c6470c820e5c2a84ad780e6194256ac10302ad2b4e7ae86a295a30d042304acf8a2a01ec1b7834893bf191c32089de958b14541a44ac1849e173a55ec4cb098a10fc79c4a9d8906119a54dc2b102b1018e03182510239296e1558a59849a08ba52bc35505de0cf41f6844907d124a61f6892894770a9c12f4a2387da0f8a510c03b0df1282e2b482cb0c390cee17486d70dd21c2c19d4a09887e046a394c41b0e5126d678e8626926715540fa80bc8e9f13f43a742e985d224c6186830892530d5417746f98c9a1cbc37486f8814707e4357864e813f028c002809e924f00b40354923842e07e248ac325061108d600983e6846708d41618232921f1014798400388920fa41f6800305dd243617586f98df20cea446c21517cd1d6e1e7843b0655116622c845d09a91d3e27d84f51c191d3601882fa8e9313c417d4745880a1cee1f38739800e0bfa39bc57506991cce36982ea8e5f000c175472b867e3c341ee453d8a2e14f2394c219008203ea391c26d0d211c86185830907020c34770833a8e3f0c84183471b8d9e1302001c6d300051c66117824d020d008601086508de31bc43134717892a0a240a047158e6e3d74301437386e60bfa389c41708363352388c3c503e615a2387c33f0e170e041854707838a) (q (ReplayFast.packedGroup 6 0x81437486591b8d2c9e5198e568db3359436c8d58944314647b683090616288428882e9070228cc7284a218a220c341748d7f1afa1b661f9844b0db11cae1f88b2714711c8622583810e55098e13185bc85d32ee4345872105d2036c7128c99144233ca174c7211f6638941748e269f6b08ac06e490d8dba1bbc4864d51842e35427d9cd530e4308043904a2186aa1c840158a20824f049c3944faf80e600ec0a28faf0c9d3ec622782591f2301cc01d81451f22193a7d7c67101f53cde28b8f369f573c0c0a7813f827e1d927c3c4f91c9d3e06228833c921b0d5403b890c81e704c407981f89efb16bc157822c80a700d40294df780ea1be2031c063174637dc18584b515351c865dc87209d2313d46b1472180523a441aa872100ea1a2c7934e919d2235627b9c4f51a053a467488d909edb004c65680151e693a461aa8e909aa333341098d509ebf09646ce4e91805201dc3904cad9ebe3a446568e229b8308146e04e9184023d7c6c78cad9ee6354c7b98f87195a3a441748fb09d2332b47c08f73040e3db2656c30b072e3e1c7c08f73195a0c2c1c08a33040e3a426fbc30b00c602dc5d14cad9bee3e1c7be8cad014a3eac1748bb91ee63eba656cf8705d22ee47b9868b195937de7c08f731bee13e46fe84ed040e37fa6fbcf8705d23dcc27c8bb91bed3e1e7c38f7c9f571364031822b1f553e1e06d8f731c4d3df606e83d71ee63e1c7d98d1109da3df41038f809f673dcc7c38fb31772342a7d9cf8100563bba7c0cf731a823e1c7b98f8106160e045dc8a331b453ec618583971d193ebe27a8e929ee708047b98d3e9f572c542db4fa1870228ca7b9c201040a3dca72cc4f51cb13dce7b980291f2a3bbe03b83550e410ba61f982e8843f087c7774f95977208046c8406384560c240bd80630215102601e8408978f00a41f98bc69f0f3e1c7ca8faf1a7e3dcc1fc8fab00763e827d5cfab00522f3c5e34faf9f5600a41aa8f9514423e827d6c4f51c5d028e10980a29c0337ec27a8e009f573e1c7ca8bb91b213e1e7ca8f869e5b0dc47964f95840e3e5274bc4f91d2d0e961d2830a9f4701dc7124f959f2a3e8c100868b19313e8e1008fa309da38b27d1c2011c563e541008fa31c4a2ee47cac2011f293dc67b88e629f533d7c7d3c4f91c853e961d1830a9f4700ac1aa8a20991b13e46ca43a5874a32327d0c68b19013e7e24384628d0b1a140fc470b889a1c2a7cec44d00ee1954385c6ef0e1528ce2268a3316953e6e1d0830a9f330f5c7cbc0eb01b93a4674884ed1d1d3b7e0158d8e9a97352c27c8d5c85d30d5476f86e70da60ba2399c3550e65360e27c8d829f2b3d7c7114f93826203dc0fc4f918d0604c2399cedf06121b9c1868732944301d45104f8b9f16393a7c7c1c90aa93e3615581c89f1713e46f34f89807610227c3cf5f1b1d3e1627c8de487bf09647254127824e0f7a7c1cf5f1aad0e661cc830a9dc701dc2268ee29dbf01dc76f4f819b4a036c6694d079a0e036c73c4f7f88c617e27becd1301b63a627bdc0271e913de615381569eef1b342604f759a02036c72e4f739b2e13b46cc4f7189da399251cc3f114713dbe31585f2988f00ac0128c469edb3a7c2768ea09ed7081c7504ea7896a055a182c2071d4d0c0e1828303165d3da60e287109ecf18ac3884f6584023cea342c1310d0a1ac27b1c4f71c513d860138d9e9ebf3cec27b8ad7840238a201fc03f15ad37566ea82071b29375675082011ba93d6e78a824b02f13d5e01f84089ea713dc6ae4f5186222ffa7a7c1791e2a092c0d04f4d9b4e061c6c14eed81e63bb27a5c22b02f53d2602184191b713d161f88701889a01dc3804f3b89ee3652799c4f717fd277e0b4834908920d3c4ef41ed83da06ba796c37704d13cae2568a9c9e4f01dc63d4f2586aa1be2166c15d05991c2e385865c8e5f0c4c3974f2183863c52786c28304bd0db61b1836c9e130e5418542a585460a9277ec4d91df93bfe19483089dfb2cc41f342a5854a3c52779c62b0be13bbe0ca817a9dd70ac42ab4cb58962055256dc5b715b616ba08dc24d023532be65784f51969329e27a8ca69917322427a8c8a8357079c06b41a9835606a41334ee7889a0c241ee830d164d3b7e226833c9daf0c9c1834ed580822f3a706c48309160d2a6dccbcf0e0a1b825e9c43d0b952f3e03b8654979b113432e4bcb890609a25e3c6dd082524c663f84f91911104e49882ec8823104c2658410978b13e46574bc383f2177c105861f0b6d2efe20c808a86db0db41344bbd83d207225ddc4c508c92ee61cb830a8e031c041ee42cd8c720b325ccc6391e4104ce0b1813285e70574179434588fe0d12562c23b173117f613685fc86430c84562446b83be11aa09ac02d02691d16278874496bf094c5ce419d8a2a2d7a0cdc19d059e066a5dac0db069916661268598975b15c4784474d8ae21d3218dc48106350dce15a8372974f110431b44d184aa134222cc4ef08b1134e12a84d2961f0aa458740638886018a197c495065d2e961e380d4925b0b6c4964b75858a0b3c116446b877e032c0da8b7488d311ac2618468974708ac78a4ba185920b2c7694b9f890e18625cec43d0ba117a614185e90c312e6e0f282ab1e912e6614f842f01e216940ba8113043a1adc33a46698cd2044a5cbc52b09d52e561df8b74971f) (ReplayFast.packedGroup 6 0x1e8c3d2801692470f341bd480385c62eaa400c8031002005a3fdc7f90ff6005a33fc3e507c615cc33f474785c61c02370c3d30dc11d163a28bab07f22f023a2c3f307ea2eba399c16f0dfd1b665c8820116fd100e20186d8844b070c112472980e6396a380c7010e231c44226844f1d6d1c4675f84511d691c066b98d71089635ba37fc6ff1a9235142258d428dff3744228844f1b8904ce0998e191a9e11447084341890a0d0423346fd8dfa38141fa8e088dfb0fe41f98e148df702e475380bc8dbf15f436f46f584da1bd2330c6610ec91bd6120868e8d531aa43b246e183ea035236cc56f07d11af615581e904cd1aee22085ca8d6f15bc20283e68d67145c77946ad85123cf211ac4e70469197e0388357067917662e484450212041c28dc2ad045d0e960b683279bc608046c042f396aa3d540b441fb888a09542e741339bce112c6f8413182da005a07ac4f901e904ae2518b98824f18fc09941258c720bca029c01b00a503ee2b7874481eb3574012cf65004901ee27f8de8804b01ec07d812502da03d400f802b004a006400080c918862fd40938c81028a36546c8844d170205b416d82e109ea1c2c1848d9b0d0e0ca41938f9b026209a412b8f5f0a2e3bd435685710c5613cc30585f280f703ec16d80f500320324092816d002e00ac012807b1885049e16d8eda824b03d40158d8101ea00ac64640fb9dbe03d207ccc0909f230c207ac65f01f204941d280770e6603d4093868b01f619bc735851b194903ee0fd8ca7007603ec09541fb9cce146c651412781ea0e940fd81270836085c3458faf195103d609283a50e6603d412b85d90d161ab46608ca48d5b15c41eb85130c563e6c5ab869b9f3e17ca2ecc73303f605b416d8e6d0d1614442ec8ca91ce200ec7a246899f26393a337c56d0a2613b449643a58d1619bc64f41259f160e940928def09ea37a2092cf8b024a0e9607a825904ae1a246f885711dce0fc46f683a51f121bbc77185170c562c946f5468981ea09640208bcf0e021bbc1f683f11dc613e47348e651ee2398c2b88f9c82e309fc12f40f98aee03e47c48fb10e0a1bbc34480f514723b8c12b8e4b1c8e39142b886090a263dba07cc1710d1232746c780f504b2392c12b82031c8e15c428b81c501f11a2632f8e3e81f318ac2f986090e2103d6226807701ea36e43268e510c9d03d6226807701ea04c434086ad0dfe07e407c86e081eb03d4776465f9772197a337cf89178d197e1008d8e824b04947cb451b807603ea095ce6f1e8a3952093ce7303f63952092c41b0082049c07d86b112460494095866e824b0104394812501f507ee226807704b21c2c34386b301e62f3a0e0c16d05ba2902064c1c10a3603240fd451b81923ee2181c6091e2106ee27d8e2e8193032418183f300521b6471181bb1c49032618186d91c460c0c1f980290192146c656801500263bd47178e29082e0c4459745df89f639522eec4fb09ee399a2bbce4909ea390a181c3030aee08041f98029037636422bbc013002a32b4064851b1dea0c0c28ac20109f6366a282c4171b350c0e1008504838332b400a80131e6a032209bc22703823c52064c0c91ea604da0fdc4fb1ac504de36c8d570193032409b84f71cd1078627d8e7283770c0c380413781921b6472540c981923d8c09b418f8a32197a064cf990402063c0b98259019204da0c7c2010aee04dc28a82590193113c01483f316961bf437f86fb0e0a07ec0ff86810e8e1b4c3598f571de2177c0fc829b04b2113c5a1863b09f60bb4177821d09ee0c0c189830f08fa1af435d86b70d721c040be86f50d121a9c3af80c906b6063c0dd8f030a4a147c25f81e10d1d15de27f81368a2b09642278b4109ee37a2283ce8909ea3a0a282c6d91b1d05c67d38de4826f113c36c8b4b0dfe1d1c7dd8e85026e177401483f3089e2d2c37d86d305de0bb434d86d91b7e149428381711b1d04de36c8e8500b600a42278b4b0df61b4c1f98fbb05da005400983d705c204dc2348aef082214142838afb146e094c21e8b8b0b9d04de28e844f16961bfc34086d91d0a3bc402d802907e61bec3698fbb05de0d3c17683b507ae037465680150026003417083350a2a277c1a584ad17761194236848709120d6c29b8af113ce1bd42a581370eaa13ac30385790aee2e8c7c24e8584b2388a6dfce85040236fa7ddc6d91c853ee636c8d569d87113472b4bbb89062eea61ec44f1d852eee5dd840c987730ec1888c3c8db30f5c36c41278082049c3284cc19f121c2a519c4f519811c861f887208db31b645198fb89d1b13d47464fb986160e5c7124a3386160e045198d52824f106c0934673849608ba093c6730e06049a338c06b00ce07c40cc40fb8836085c3278f590ce21abc07d812912453cde00a80131e6d1b6636c82011f6f366c27a8d949f670aa412f49df87e600a44ef4f9d8c12165a7cbc4f91ccd3e4e27a8e549eeb00cc7ce46d99f2e1b627b6c6b3178d3c9e20685969cb7051409840a38082028a728c6810d5e3e4a6bfc44d0e1d35f603a8f268e431c84185470f8caa1bbc387441387e2104a36cc0290db12c9e1018d0094431c2421246d9840232b400a80130db22884275856b040a3dd2510c2e90db2144472d46d986120c341858381195a00540098a2109d615c42b583970db22c9c2278b4b0dfe)))) (q (q (ReplayFast.packedGroup 6 0x1f6a32bc0b30b920f4411ac30b066102ce2e285c90af207b4009800902da094c1278255046e0b24167804700ca01ac1e88269092e08d42c5865706560b841788405021202cc34f867711f61ef441980f1085e0fdc08981750cea21b45098ed9015e02944058299029d19de004806b00ca0b2416782770d4619dc3d587af08fa0eb435587910c0e0d7436687528f23147428f85251e2606bc4b046ab83da01fc0d681410f32021c3c846a383da0b2416788d9119211f41d686a30c0e1d4c366835d00fe06b40a0884d010e1f82351c2c9059e147428f85251e2606bc549467782c2011c0b6823705920b3c078842f07ee044c33b86671eba1a8c23e84730902207c46587d702ea059c43180d11db11a8e31d86ab0c0e147478986a311860ec446746a3875a0edc46e469f8f3e21dc444887f10f2058423e83ad0c7609dc21786a31eba181c28e851f0a4a3c4c0d78a64816707b4273800f09c60b2416184ad096a12cc2f8834b04c23cf4059869f0f3e037c3e7469f8d3e2412059c0b31db124163ce80df0f99195e0f6800900d601941e88269165e195c206469f89c6139c2f8869f0fbb20cc41587f10576205a34fc16d02ea04cc48287b7158a23ca1fbcce519e2105c674423584aa0024129806509ba093c11b82351bda0bfc1fb80d11db21a7c07387dd16fa038c3cf4b7d8fca038c3ca81750f391f960b68d85040237ca3eec00900ca1f7407187948fbb05b4071879f0f221e740ba808f0f3205bc1f98d868d3f0024032804702da21f441287b110ca05840e78175052e037c3ee808f109205bc1398b7d0d3d0fde12a800904a601ac03283d10b9213746f682ff065607b413482cf1f4a0fda399c7c90f8a1ccc3f24ded859237b4704c4931bd537b60048065012237ae2018ddf8f62037c3ee4a4d949a11dc523467382da19ca09fc14d027e18926e3c4a5095623fa6d4c57f048a16f26b1c4e30aad2ef65de85509783139c0098bc09a933e5c1d24d479b3608047174d4389fe39226a0c24d055e08ba622c87f060221ca621c5e30a6d2f0621d83e688bb117426e84e300b213342b185370bc615425a8c39104d1296e009816d020e296c0864b2f89ce004c572830a91cf05b467888c589f234e2427c6f70709100e07380e30f210a1e0b6819a84ff20bc418850910350816597815883db138c0f6848d09ba122c102827f0a7e0024007848f014238346f182871b22365c1ac8d6316a10a1e0f6848b040a09fc004800f091e02846f18c42840b07b424684831bc6139c27185f7050e213c462820508a2362c7af889a840b004c0f684830806138c0078e0d1bc6368c1028dc6918b004c0f68483050e100c27384e3091a17dc6f18daf040a377a427c01303da120c14384031bc635041028d4684ff138c0f6848d0906139c13f428789c6003c0f68e0d091a120c6f184e70bee0a1c44d8d491b16096469f41ed9bc6139c009800909ba003c2718deb0922121c17f834b07d2213c5b388e7118a212437f860f03da06c2462cdeb0922378c26e800905fe004c24a84e7090e0fa44278b67118a1f7400781a3010e0284622484f89ce004c6f5848707d2138c00784910696137400482ff092a378c3058bc103da016c0d886ff0fca232c427889b010e353c6a18e6c989b08146d44c45989a378c1028c449bd7139c26e85971bc6362c6e6c2051b312d9e5b38db507f237326a4cdaf1ebe3522143c4e709c617dc37f41ed8012003c24a80a101360a1c0f64de38402374677d83a49783139c26e8bc09b8b388471e82591aa936fe1fc83f51c6936e61f98e389ad308046b44d7b84023daa6bbc2870a6635ce0f781ae860b0804182427f84fe35cc02d4d75875a0cdc1c348699f1a21a26b9cfb30be135c67618e609adf35642258d5a9a9f353c62b4d63834a32341d24715830a1c526a7c35518b5350e62a8259187d330627f8a36810702040418842993b011c0894c3d84be1e8a61bc5d304c130d621786a29863139c0b68f7d046530366068c37042a308a2dfc2470a1616fa612c1df019906561858b5b095a09a20c9c193032a099a356c4950d5930066128bf7040a3002612c201040e30925e5cc3517fe080c6114b798ae2145c5bc4bc787ce3cac1a64bc18c26165a43dc87910f6005a453c3c3079e3c1a452c8a5114e13aa50cc4d916c22ed235eca190d790bce50c82f297772864796436d94320db20d4ca190351101e50c840683d728640f5432194320c8202cca1900b1133650c84cc899328642644b9d94323d52134ca1904d1099e50c826696c3286418584ad16b60f9c77e8bca8b1b08ac0bd85b304a616345ce4b4980fa2d22049c09316c12ebe59c8b3b0bae2bba5d5c41900863d62181c4ed06052c8e03e8b22803300640984b99804e3d625c9c51305b23c3a5c0c4ed160d2ae606f8988804301bc0104a1994322e4a49cc93901c6273217cc36705f128661008b80941f13fc1d2472f8e5e2ae40778a0e8e5f03c40768a188d6715c4359403980721cba5c8c49502812d5e2e7843d07cd2d2e21f83e696872e2c2b44b2f855a04240aa4b258212055a57dc5b30c6929062f283728e93128c2eb86251e82180a21bc40d0e92103a0a3c437009a143c0a380cc946f28dc6ba8c3d1d8128de4ef8ec908a235da4efc44d089635ea1c4c301071124b60b6822c8f47) (q (ReplayFast.packedGroup 6 0x2142918bd6824f024c05985c50b92094c1278255059e0e8c1e383c3078a049c35587230d5621b443988850a1a08045ff4603842e084c60843a383da004c13484b5020a0e8c3cf87930f6a03dc25e43a383da09a425a872f097a12fc02482f30eea0cc41d180d6897f05b425f8bec897b05b425e8b7d097f2f840c28be2897b05b41998371199e126e0c58cea86e3060c1b84189812602cc2e285c904a6093c12a8189093607b4273801302da09a45ce84ad096a1efc4458105069a1cbc47f83a106620fdc45f804f10da08545f8449b81260f0c18480b304aa093c12985c90b8a024c0c4849b024f024c1e083c70756095409387aa8937171404984dd078600241e082fb078e02cc12786ab0e462414439418983da002426e88130f2a20d45ce83c707860e441e0876f10360bec5f5409384a6024c0c48823094220a20c4c2c3046e095412782530af217140598093031217240f6849704d20b2424d84bd10da21e40fb825f112912f604984a1049e094c2e285c903da125c13482c3046e09542bc80b30312126c391887e893705b40278049066610d4253849b097a0f4417988bf116607dc587888e897b1dd43c7878703ee2c3c3bb443591520f443c04371830e08546eb43339e9a060c0c58dfa831312fc25e84b9092e004c004816d001e1e7c3ca87af094e126c3df87b70c6a2c3c2f185d30f461ef40fb828f04da21b43018f4d0eae06243464093816617142e48253049e095416482cf012610d43cf87950ece1ebc1d981270f561a7c3cc81af035a0dd41b883330e461d4e02687a68d3f094c12a84350f2a024c3d787670766049c3d5824f0f3e02cc2e285c90d3e1c8e601886c8d3f05bc02687a707921a7a093c2550ece094c3ca824f0f3e02cc2bc81ed0012003c11b82c9059e0b0c1a787230b161ec4093809d0282100a093c013001205b400781af1aee147430487b904c21e8c0fb828f04da21b4093818b1e991c8e3b381db02c608dc16482cf0f7a18ec13b847d0e461e640d781ad0a3a01fc30387530eae196c34680cb052e029476c879c8e470d3c00484dd001e138c0d1816f010a149404e853f189510d604980b30b8a17242bc816d04a6093c16482cf18121e0c40988230ede0ecc21a81ad101e30f440f80851842162c4198c0d0a4a3144631821518dd10d612987831046024c3b783b3181202cc2e48435187a207a21ac07f04a61dbc127881302c202cc2e485790012003c11b82c9059e0b0c1a7809d035e30342c586091aee2094130882f086a11dc40b863f03be1c8a606c51d069e1374271853719aa20ca3c1cc0d1812024c05985c90af2002426e800f09c6093c11b82c9059e0b0c02487750f02308c03f8c3d0efa02741d681af0a3a1e0c2c5878d0a6e335613b847d079e181c199875305c21b341ae478382c2139c26e85970f0618246bb843508ee09843c487770c7e0774391c28f0e4530f61e48234984705b40d6877102de3d340fb825f0eed303605985c504a6093c6064c2181c6209260fc0e310f9307606f87c4981b05b4606881316fa300c27c8c049807307410a8201180530760b68c1c981b05b4436830b181a30761008bf29813024c05985c504a6093c1838c1d10e6206c3558c0916fa30345fbc18517ed307660e804f00961dba60ec3071812303461384fb184130361008bfb89fe2fea604c30702da304427d8c0897d7012c57c8b7d0402307c1888c2096fb05b46064b2f830a301c1888c08920b1aac482820115f32fec7a88bf890db21b45fb4ac584be223a3f2c25918391f4612f88168d5701240278778812702cc2e480130012003c129824f04aa0b2416180930fca0c1c35587d10f4e1e7c3ca8905152707dc61e4905920a243c43647d18b9202cc0498253049e095416482cf0fa206b404787e50d56004c08480df060e1f5433b80f894cb139c009834c8fa30b24161825f0fa1230e13088c290db05b443648c39186204c40d881703ee25864878c1f18420c44611490f95f20c5418c8e74920b2fdc6d083151b4d230e0b688c3107a21c4447816f009e2fdc601821517e5230e0b688c305e6013c0fb883f02de3d32461c16d17ea05bc41d81f710db30140c28c228fa3172405980930fca07b4129824f05923cf406f87d50f8a1f3c3e887c9009e07dc0b78bf68fcb07b41e88331165e09a2355c00909ba243a32bc81102de20e2322c301146d0bce409804f10e5024e05985c90cae0f341678255049e171406c80d704a6024c04886ab03da09a400784e30c8a12bc31782f30e67037c3994645879a07b427384dd09c62c1432283750a623c9a355c7950f3205bc34fc7af0f3e004c18581090f6a0cc43d383011b86335410b8da08caf02cc2e481ed0026002426e8253049e0954164865705f60c1c21b81090d3e1e7c3d387ab0f621ed43d782e306021f9468c82131ce91a7e18384dd00120bec00981090d3e218c07cc16d0d56235c02780f88d3f07b4431869f0cee0504047879110da230c46bc81301e220a2461c04f02de3cca436c84706022132431c0e311551e46431830110461e444234863905221343c8c04f02de2f82351c72f0d561a8a397c72f10fe03b4402472f81de03c43fb46ab9a32349418c8bea8d4705b4397881b115e0fdc66a818317d51a7e34f830101c2235a34fc0e111c519de3ea87e10602) (ReplayFast.packedGroup 6 0x11dc7bb49c5938a272c4e489d30ea6273c4e6829b076a1d1431c84a30b4a3d1a38fc5890a560b3c2e6461b8c32186c2c28b808a531244294861a8cd70a84312435f86be09a2196cc1705c22fd41d2816d1832066c19681850622206a1c5c56d09da3e7219fc007045616cc2808108867b0e2c38f40f386aa19ac19e40e584b201dc228833f0dd61bbc34186af01e604bc0728bce87a30f0c1e880ba96a30e845a84c4b8a2e3c1c2ab81e91f19309e27a8c26987b18cc11385b6987700ac00f8bf4986b027c356853e984b15d416f8f0a9847113c2288e4c89f713ec72f4acf899e3c8a0f1c1e3035e2b3c0d64c1189622a6a607c34d181b0f9c1858b5b095a120c59882689813080474c83f31cf9300e37e818316cd2fc60ea8273057d0b46221843f099e132c168837a8beb017c2fa4bef82c230d25f6c4ad078209a25f5c43d0b652f8616082cb0391067e0f281c90586067a5ebc6cb0ebd2e3e29d853f0c2a2a4a5bec06b00ca0f4419542ef85da0bbc1ab8c3a96e713442d9458d89b216343204b6189b22d841a64b2186162d6c5ce45f583ce2c82281c2b50a0512263568f3d091217d2549c1f30496099a138c49d0c72057c1388a9296b307cc5a18636961f18ac28b85528ccb0ab43324389875e0e22562c63904da2a4e2ed89b4920b12ac0568faa8d533c0c35481b888030acc31a43e588020f9239cc53716b214ea1f2c3e307ca136439c4397872e1c7c20083fd1e1209a233ec2ff0cfa0bda46bc2a303d5229e1038d68911b0b7c16e86ff113a20243f3811f1a7d06d659e81b505e509f613e8b8e90db129c1d7871c90c7057c2408ad3063511d60af84750e39091612285c08de31274378452b8a5615a241dc58b0ba11f761cf837c8f07039c06f895c8ea71d4c3c189f108de27d23c1c47108ee28023a9c47b08fe11d458c411381da08f40894645886636a2301c3d909322dc21a2c11f094a0d122e3c1010a0712dc0ab43b7876e15721c4c4a1071113260b084390e390be618080f108490bce1df8c2484c3363c72281a518b10676077811281af11cc30340b38a0613bc0ce84c905f1024e12784e70126035c05984c5096616dc2e540b381ae07b4129824f04aa02cc3cf84bd05e6098225ec441078609a2130c25501260024129806b180102ce06b80b3012607b4129825504c209a41e383c30b8a0dc660083318d561d4c3b342618166024c273801300121374129824f04aa171c220843d021201ac79883e7097a0984088833084c305b4301886c81af035c059826110da1914049816d049e09541b884bf042603e2130c261012607b4273800904a6093c12a806b08821aec13486310b6d191606b82610166024c0f6800902da094c12782550f3e0584322878301f1191612a824f0f3e058413080b3012607b400482530c8a1e0e032806b08821aec134878309c618c42a847838b3621e411b82c9059e15a431882f511163b64057863901a21fdc0d682a110763c1413981d51e39191606b809309f22f2a11ac235111a2fc21b8c013021108d60b686030432309a06bc261016607b412a804706e209a406b86450ece013411a87a68c8b09840f6837104d2035c02380b3046a1aaa1b8c0b30126139c009800909ba093c12a85c7088210f479883e70662013c431433182da0ccc3cf87b106e21bf206bc2cf04c2011c06b80b302da094c127825505920b0c19983310c8a013c17981f7158919160098009001e0b241618a930f3d0cc62208fa506610986130825504a619142e2c00900ca0f4403542618f060f4412a824f04a602cc2e284cf0126004c004816d001e0b2416185cb0666229c0fb82610eee01243d1478384aa093c12980b30b8a133c049816d05920b0c2e5833303ee1e0c02786ab111e0f4c78382608f07004c004800f0f4e1e8c02682610ece0f4c78345c58f3e0bcc02483d10ee903e66028c0f04062fca059c0930b8a172c0598253012600241278255088201ac07c45c58b8e094c1278813012607b4004825505920b0c2e2878300d60f4413488d70c5a12bc25b861904c21f7246bc24f0fa3139c2db47bd9a62335c1018d0a8f0702cc322c0931801171612980b30126002412a8065180103e63ca80130212235c5f08be704062fba059c25304aa1e540b0824f102608dc16482c3016603e42cd85c507a20f3c3b7882f03be18fc46b825f102e07dc147826d16e517163ca87231026002426e83071036012c3b783cd05f6243c0fb87d081f303e404985ca83130854093cd09082e3432059c0f90126172c12a824f04a6024c07c80b3008e208c0f6826909ce004c00784e3061616dc41483310c5a12bc40d816910560d3432240b383da139c5ce85b7016503e6023825304aa1e54009800909ba093c220843d0212235c40d83091e6203e418983151a3902ce3ca881303da004c1348b9d096a20d4082872f1052169468a8cdf040634ea049c1ed0026094c12782550b9217140498189024e204c3ca80b30e4609a425a81050e5e20a42d28d028e470f1c1e1876f0d3f012c40d40b384a609540938189012602cc2e285c903da093c3918269078e1a7a391c7951026004c25a81050e5e20a42d28bf08d3f049c12982550f2a024c05984dd09c60b2416783c507820e8c0d785370b1630821d1c81f105e1dbc00484dd001e138c04e880f0a76))) (q (ReplayFast.packedGroup 6 0x1dcc3ce8273085209040b18599023a1fd402382a1057e16d43618699084a13fc0c640c78c7214ac0fa82cb039603ac0f68269092e35dc14f85270b32047402386d9018e09042498f1f0fe60d4c3b84493848218e450986970dea1d8c5f88625186e20f2063c1f303ea0b2c0e5880f0a521dbc3f88695014e196c06680c7077201fc040881f09261f12295c5690c2a099a294c1f503e61dbc1a987f08a4f004c0f6826909c6115652a81068257024c0b684d3125a2dd43df8799051a0aac15681990c7209cc3ce87930f2a07340ae8f0304823c72036cd770126139c009816d03f609942e785cd0abe2d5c26285d9046601b42a584550f6a1e7c3df87990f3a169413981cd02562e341008ba888ab05b41198d7702c2038c43e884911c623bc4328273039a04aa036c16d046607b427384dd001e138c22985310c120d24230806d11662294455887311521e9c457833707b203c4696406d801e138c229853106920c2400484dd1e6201b43d887b50f6e1eac3d7833705c60c04759445389c62c12036c16d04660c246bb86150c12114c16281f503e601b4461445382da08cc18480090332099c17a806b05621a8c397879087e30eb457c8319062636f21d6cbf91b6e061c6c242d585aa27ac1bfc0e3127d0b560738ab8858f18e44da42658b162f4a091c2530331031631c829f09461a4204fcdbf1b723972018c2d5006215c404f82cb059e03142e884cb02461872062c03105aa162479a409f80620b542958f3480630b542cd809f09b215ac2b985a90b561344062853100620b2414182890ba2109c21e844105ee099416380e7065f038c4a242c78e8a039c10dc21b058e0c960718940843727b44ec89e1043624fa163c477076a09c431c84a31e8e0a5414d89d684cb09944ee89ff140a250c4f3821b8472069c14d80f103ee1d7c35c821a84cb097406f815f131226a44c9897f076a18e4251847f052a3d1a12ec0df1345063e31c84a3031d07565b38d7b030a05ec37e418f876a3d1a018c0c50a66134430c84cb091a125431b85d100621e0c49c40318c32123424a8031031e27040718936831f039c0c741a7853618a20c7c0df12ad00c606285310a662e7c30c848d092a063c11b851d03aa097431c827302de00c40af8087034e1a94363829b01ce037c4ba403182de09cc0ea803116ce27744a189c513fd00c60b784cb0cfa00c45dc817b0d160dfc3708265010a1bfc490427997ae108a12ec25d140a09c6071894a84bb039c06f89a8831f0c940c7825c84cb05bc6008c49030e310212ec7831395063e0c7825d13e625044ed82731389097613c825d01ce2c5a12ec15f0256039c55f418f83aa291407389bc813f027c06281238a4e2e5a062c5690596185a04fc2d50b36170c2c4858b16862d6427582c503960b2c0f781e903ea149c294832f1626150c0c78545018a18e404f812314ba272c5128a7d053e057c13a82411e85048e2cd825d04ca048c138425d93ea039c58c412382460972138cae101ce278a091c639052a176c782875d1e361afc09184531379097652189ef15be090414a8270813f027c3a9859b04ca0b1c1d68455066e097457580e713c9097624e8639052a176c781875d1e361afc091845307e1048e137812304b9115662d8087010a247448c85db02de37221d6c455075a0a5414f8aa0875b18e478283ad13d2039c577445593f6039c59543ad8ec2196c78d83ad08a6270c4928a2b010e02ac065445382de2dfc37a42c78c72166c16389d114de289c544815f052a129c3ac86f4858f166c24e8575052a176c1638f030eba1b0422a8453066e2a1c1ec8a848aeb271c0738a6c858f12742ed81231376246c0b182c687e3270c19b89be818b027c062832587e227e2062c0c518b60c9419b8a0701ce2cea1f8c0e716390c964fe80e716590b5638f82d50b9e1734265858509d6149c2b482cb0a2e186a16ac71f0bf616e416782c9046e0954129824f0ad2147429385310a6613ac2c286bb0b96132c213843d0c3217a417b85d30bc215d42f382d5064a160c1f88acb01c625f22c1ca5101c6256a1f8c16f07e2160c5798add15fe2bdc57483d905c636d22c1c1f71b3e36ac1fc80df0d5a28121f8c9911332261c4d481f705c6367a192c95d064a0fc42c185a516c62f422c1c16112aa25d44bc816f07b22e221f8c27309460fc40ea812b058e2acc071896e858f18e414a82c70de90fc631c83f10c4e1d8c3b2868d039a160c378c6f108e211dc52746f1949211bc52245838c721c7443683b51486152c51443f1852a0a6c51643db876a1c72192c3250c7228c45238a4d12b2294c14d83b502c21bc2192c27303aa05bc1928ab5159a25dc14a849d02c22b12192c63905360c9457a8ae31302127423883b502c21a42192c1f71b3e36ac6d283f107b60c942c1495d92ba2c2c071898a92bb257c51a8a2f147a257451f495f84e607540b7898d12be2adc4e28988931b2aec4c689c582c204aa4afc4a307b2373c5c485a515620a5456242d592be0b543c189c492bf299c54c8a95150629cc53d8a9103ee0f641718e7885ab0b5452f8a7514ee29a44ae8a7885ab0b544af80e315150b564e48b9100fe0b524e4ca7f15022984535895d87b216940fb8e9a85ab128c31c83b505aa298c4ae8a8d053616940b084711e8d0b561da874505aa) (q (ReplayFast.packedGroup 6 0xc416c82df092214cc16d832b05ba063400581ef0b9613442e8859b16fa093c0bd82df05b2160c2da81d50e8a10c441086f1106e20541da829b0925082613482090c16183c2e882cf0ad1082601882d904d2125416f84910a66082441380e70f8d082601882d905be1244134849503de082442580e70f95082607c8269092a121c01882df05ba05bc16c818d05b60cac24885fb04ae082437f85891169082616f82d905ba36d46d98dbb168a112c07387e681f300c416e82d9031a002c0f782df05b60d14195853309220d442ba80f904d2121c309860b160615a4380817903ea20b4428806902de0eb207cc03105ba0b640c682df068a12441a88e370aea0d14299803100160b6c16c832b041201a40fa85690c1208a42e786310a560b7c24880f905ba06340f784e104ca0aac1568557095a0c44435882d119a21444748809120e073c1398241076a11dc21882cc84130d1401882dd05b2063416f849106a203e416d82091c6e080418c8af8845300c41a2853301f2093c12a8201045115d601882d905be0d14248853305b60cac26885850ba112462c5848d08150636248818c86a30d1429980f900620b6c16c832b001607bc293853104aa17442ba81e903ea05e403483f084ab095412783508aeb0d142b4861304d2182430a803101f214cc0f7853105be138416e85cf0c6215d435e8557095a1bfc2c4c8cd05c623a22bac3ef006114ce12981f30c6e048c2e7852b0386162478a41ef83de14cc2b445318a4e05bc42582e31089149e41382e310410996114803101f20d14293826904ca0d440fd863107dd0c6616c82db062a0c646d8435180160b6416d8b7d0ae909961a282290a4e09a407c803104ca14c416f82dd062211a41a8453189ca138431785f9095a155a293c0f9068a00c424383510622182c5bc85ca86230b7c16c82db05ba0c42132c0f900620d1458185330a9205ec00582d905b60fbc0fd826516fa16d42e4818b165d0fbe27285b686231c041888a3686a322740fb8882845300c400580f905b60b641a2832b09ca08245be806904aa13440fd81f50a5618cc2db420985b20b6c4b040f980620b6c16c83450656002c448822910ea07dc10484d10c6e2df440e817b06662f2c5fb80f8841300c416d82d9068a0cac448822910ea07dc136858b115a082412981f30a563c8409142098af20b6c16c832b10ea08e416f84e509b6138416e881d02f60ccc29385690a6214cc30988a5108209a40b784971b3e2e141048da51b462e1c1f786b506a1149e40e800b03d207d4430806902ea3012114c03105b60b641a2832b0016093c56085d1107622b42c4881d0a4e08a40f781e903ea21040bc806902de36546c0818717e908a6127852b0452134a293c2db05b20cac2934589849e07cc295822702450d16018843d088a11041a288ad0a4f038c3d443458b12149c018800b0882111421e834500d616640bd85750bc215a429985d88bc315d40bd81ef0bb316d42e4816f01c61e6a2e4c0e30f2d15d60bd82d905b60fc457c85750f2d16d616c82db1096031c41345998b92166401843458b121724018801500161104222843d084e131426582df05b6004427082dd03e615a429585310a66182409184610342070c78a82af055a155c56786ad026a0d1442587df1002231c4748087024230fa1a2c3450f5a03843ec434585be0b6416e83b505c61c0440488f510a2227448387e70c720d122ccc59902f207a4155852a8b3300542ec82328b13149c0188441088a10f42e682530b0b093c005806b05b20b6c6008583121e15d43d081f70f49160e16f82d9115a075440e457585b20b6c487804f103207dc40a454385be0b642ba45278062111421e84cb0b86149c2d685430512160a2a1c0150212149c2658a0b098a150c2c1c62b0c31150e16f82dd0582184423085428a4f132c16f82d90a4e18641448575813e15163ef80df0f65150e16f82d905b6055c4468543013e08044728e230832389a2a1c2010a53081c689452785be132c16e84c509ca13847bf44938c723d1a15fc39b160906362988378821f195c0b787f310b2211c036c29d120900c6018816d012604ac6bb800909ba01b4087818d087a111422087990f2a0c2479887a700d6031a0c6c09303da0632087c09303da043c0c6c5cf0c6209a2087c16d012604ac6bb843d1842043c004844100d6137421e8f31061205b407188ab1092031e0b783f080db00c40b680930256139c009800900da031c087818d087a11042e183e700d60afc600845580121374798816d009e300c45542bf80121374798801309ce0f9c04f8824831b139c03685b7021e05b404981ed0026138c2e8883b04d206340f4845516e9063600984e707ce07b413485b702da04ac6bb84e30ad214ac30482ab0aae12b41cd86ad0e65031e018818d018e13420c6c03102da024c09580090f2a06340fa8065018e174460084410661063601885690a62024c27380130012137406385d1087a0f9c3d882ff013d04ae0f98198818f139c03685b70b3635dc04981ed0b86162c1348497025608a429581e903e607d40e580eb03da09a424b8d77001e031c42c883510de1e3c3df827302de09040b185990172203414e8353014e284c5b5868e818f18e429581f303ea072c07581ed04d2125c6bb80c70cae20e4433881110ca) (ReplayFast.packedGroup 6 0x7ec2e784cb098a0254047805b018905ae78a8198811f0a140478140818b039c19780c5161209c425180e30c720fb40708941127e252449e83b505c604b42eb8bb115a5031619780c50b4a09c42a3837302d611840718947129224d415d893c818b038c49d409584a6013c01881f30ad214bc1f685970ad6173c26284cb03f615bc1c5853505ee144404a828d04ce066414280c51e2a152c0b5846102f503160f9828d04ce0a14262863503d607540738271052a0a7c4ea409584a6013c01881f30ad214bc1f685970ad6173c26284cb03f615bc1c585350a220314232830916120254142814116f607d40c74095806207cc2b4852f009e0fb42cb856b03f614d404a417b81ce05ea0fac1a1026a06b20eacba10d79063e2888acf1736155a04ac6d901ce0fb40708271065e03e41bf83b50649023e047809500ce0682062c253009e00c40f985690a5e0fb42cb856b0b9e131426581fb0ade0e2c29a82f70a22031431a8547058205ac07382530b9e132c262846103f605ec0ea814082f7038c4a389410e8e24fa0b5c465068d031626284cb03e615a429a852f07da0bdc232851d043605ec062816b03ea063a0b5c16b031f038c4d7899107b20b8c75e40c582f603140c780e31365063e096874b1e363c0c0718208818b086c0fa8b4e809f07cc2b485350a5e002c28e8253006213442e685d116be166c26584c505ee00442b885730b5216ac23281a1009e0a14133828d018a063c10dc46f08f211dc58f418f82f6063c0fa812d0e963c6c3118f0301c61754104c4a3135507d607189ad014226c44c783d9100603e20c7c18f03df038c4db418f8b02038c4d789b313220f641718eba82f705ec071899882f705ec071899682f705ac071899482d71274781875d1eba04b2062c28504ce0a3428e80c516322c7458d8473093a175478182771e821812062c28504ce0a34023851d02d605ec062808f028105ee0bd8b3516662cdc4d1863b093a05847a3417b82f62cec59f89a91596126431d8161047203c4334417b894603e4781816105721d744d289a71eba1754302416b88e211f459c411382ba05844a7404f83e615a429a84cb098a11940d080470a5e0bdc3a9816b02f607ac153828d009e044c4f889ff140a063c4f5411384e20cbc25180f91e061d7c333837f076a276c4a08113137105ee0bd874504360cba0bdc17b128627c44ff8a0513d605840c7416b83e615a429a852f05ee05ac14681eb013e05ee0bd828f052a2b2a0bdcaf305362aca0b5c1f30ad205ec0ea816b15fa04aa0eac1a91e4206620bdc53501ce05ea002c00500cd05ee070817b03aa27c44ff8a05018a03e20eac0e104ba05ec06f89a9122e26241de80f882f7058c0af891e81f3128c24940e181c203e423c847b13ed03e607089f109022c6a070c47708fa11fc50140c5876a0ee449540a1932e0ed44c7404f82ba05843a2894e80231504583400b83e615a4129803105ba136c27282df014214d4062859709a217342e88ba7031a132c2628427009e118c323859b09b613942cb82df05b214743a981ef01c21d1400580e30f81002e00a800b0022082407c8f0309261d747ae812d117a0ed446a40f9851a0a5415081eb0ff5038600a800b002222b446388ed11e223a440083b50baa0492062c1f30ad2028429a82d905b6094c01883ed087a1d6c5af85cf018a03e423684c3090606340ea80e1045604aa070c2530b9e07bc2cd85790a3a134c070828d054607d431c82091e061d743b18f5d04521fac3f1817b0fa508a613e88fd117a235448183b5085611d2104c49d095620220fac7ef01be1f02070c2530b9e1acc2cd857903460b7c16c82db05ba05fc0d4826703d609ac070888d0e0228dc0138ee5063e1a7418886db068607d402186510672393a0fac2db05ba0bbc69741ef855a0664115815683ab094c21e85cf031a0fba099ccc10265063612985ad0a923c5409540e19206227448388f501c21d220bdc2770e9103e60f980a10ad214d421e82db05b21d6c16f800b086d038644e8295120d031616f800b091e10da050c2df05b2139426d81f30ad21444018853f018a0384050859681c3094c00581a102460b6427282dd09a217342e88ba700ce30f4265892304ce024414540c584a6136c09184e5054a099c14080c50b2e134426d84e50b2e150a062c2df05b20286245843d0819013e27285b70b9900c607c82830062094c0f98123054a099a018c03100160314220844505ba0b640c681ef002201ac02781f501b21ab4050404f818a11142208031001601ac21e80f905060b7416c818d03de004404e81d50e2e151416a804f001601ac070404f849e1af40bc804e818b03e4062805a81c305ec027c04f0f2e03843e3404f85b20b6c1f8804f165e30ba027c04d009e1da20eac00b0022027403482d905b61c5c2a282d50a4e14c41718af9009a1dfa062c209092e00c416c82df092214cc16d832b01f20b740c6800b03de13842e9862f0bd607543048b030ad205e452a81cb059e07d42e780690b3603142da88ac818b002c034817909ca136c270826504522104452881d10c21dec46088b104e609040b183b908520312114c43104aa08a41da83bd0efd099623b846f1199095616c82db106e031c42d42298c72188409287630eda058c38e41d581f217ac104862f092e))))) (q (q (q (ReplayFast.packedGroup 6 0x90c4c980a11311037653f8a75014311f41ed402d811e110405a817304a6173401780950946166c222843d098a07cc06e8089174616ac0708227002214b457380470db200b405280a1151e2aac14f81cd0d5102860478427087a111422082530b9a166c0178095098a02d406e81f3011216ac008852d0db2038c050402d884e0284262815b01c600b40778a1c8143269c4cb896d014211dc14f80f881bb05cc0bb81c3038a037414d813102f61d7c35c8239043a03ac07b815b12a5037656480e312f502d6129812a812b094c2e6818d011e111421e819104a61734017818d011e1104222843d084e147431d80951352264423c8581025a1d443aa86c50d9202d42a583071342128418083af176e1c7205ac2530b9a063404784450882264421e89a9084e07cc04485ab002213bc2968ae7033226640238ba305c604f41fd84191a3d025631d82530b9a00bc0c6808f088210f421381f301c603745488b0d012a022455685ab039a00442968199163a2e8c113847d076a099c05a8499094a2cec3328a1e816b090c0b0869105222bcc06f8281140902560478441087a063458688ef0b36109c26284cb0a3a07cc129854b165a128404a8b3b016a11f458e852d0246004479a81770ae62b2c23082f9066a1c34367816a816b0ebc18084a102c218ec5f786a11eba1bdc384860502d6107c2e9833507ae118204ac3af060212840b0863b08e62fbc3508f5d0dee1c24302816b0896107a044cf15024500be0c6808f088a10f40178103166d00be0478441088a10f421384c509961474044802f01c62cd2048c0eb02ad00be28e808f09961314213843d088a110404481610c72187c2cd81f3012a02440db80e301ba2a2c05a81cd04861a3c78d8f030c4612ac2e985d7143600bc576409181c6058431c81f301ba2a2c5858aa70486152c59484a7075e3c14249876508fa12043468b1713fe075c497812301220714370409584a60a3414d829f04ce038c5638ba1154d022631c89a3131626b409684790e961d5478d8089056e0a7c43689690a962672044c59b1e06188c255849d0ba6175c4a889ab130200be398864108c900160f985690016023c2208445087a109c262804f0a221474129803109da170c2cb838b024614fc2b78095000a00bc08180e3131626b409684790e961d5478d81a70a9602244b4818f1355069e31c8557133a0714436815d153625420c7c29f093a1754313410381c626ba017c03104a6002c02781f30ad2023c21e84450882170c2768123000a13141c58597012a0c242b78579084e132c28e802f0a9605dc0e1826704d6040c071813482f7169414d823d01e204c4330821c826b04d40bd8971131e04c47a0818e82f7128c0bd874b031e25ec4d8813108c21d8419a86cf02d6267a0c7c4790c0d05ee2518f1b0dee04c44b9897906020ebc2308335070904d64d989b7026a268423084790c0e128418083af066a213c3a541318b4a069a081c26704d60f6406b81ef01c6263c4bd899f0b4a0c0476340d789320f64237863b01ae1d2c3a887551eba3c6c36483fb026204d40bd871d17de2ecc18089a0805f144429f84270a3a0bd478a8089005e11bc1ec849901c2040c31d80d70e961d443aa8f1b0d920fec098813502f61b6438e417b861e0c5c762413581c62642098c4990baa168c310410387b2038c4db810305ae26142ed8e608207039c4a440e184d6099c151827704e609b4538402f805e09dc1398a96805f00bc55789b1169e2a5c14f81cd02c2090c31c84a30d1e3c6c2d18f02805f147423c86070e963c6c071896b13660a7c25186270bae016c4c1400583e613142b484ed0716165c04a856f0a2214fc2bc84cb0a3a00140bb82f5011202d406e802f151a269459c8b3b1552058431d824309460a7c0e6868d058e1d5c5d7827d05ae280206ec27704e62a3a017c0dd02c200ba06ec9a901ba269a017c1f30ad215e428e80e115222cfc556863b01ae090c0e687570d1a0a3414e8231005e287a070c49903e603745478aab04860a7c0e68ac515e20b5c0f540dd893207cc2b485790a3a175406b874b1e360b4c313828d053e08c4506802f820600ba05acb3515162cdc4d18aa7166609ec0b08243053e073424e85d5058d022626284cb15a100be0f9856909da165c17a84e70a2214fc0d082ad099600bc1cf8135016a3bdc1bd402f898a0562016c639151e269c5558243053e073433c400583e615a4288853f15fa3c542a581a11536042c00280d5011a022406e8130800b0014033802d005e03820b5c301075e0e12070c37b08ca05a2062c0ef01e2284204ac54916123c52047c1f304a618dc2e784ed011d013e00581f30ad2094c2978095009e109c31b808f0b9d02560f982530abe2e9c047c56b0021013e0f985690a5e002c1298031009e15e404a80c50b2e0e2c2b585cf099613140fd808f02f607cc2b485350a3a05ac07089a9134e26244a189a3132625fc31c85d709460ed443140e183e615a429a80e10a3a063c0ea81eb81be280a0eac26d0c0e1d2c78d81d501be27fa0eac0df140a0a542eb84a30c4d063e07089e715e62b845768af115b209d431c84a30c0e0ed47ae8bee82d707cc2a48b0902d505ee062838b00b5031612985870021025602781f30ad214d429785110a3a094c01883ed0b2e0bdc1c5856b0ade) (q (ReplayFast.packedGroup 6 0x434090803103da05b40c68b2104d20fdc2578736831b05b41948bc107ed05ae0b684bf031e063207cc0f90e5e1e4a09fc031002605b40b5824d020e04fa0c7c183093506360b684bf199e061c66d416b80620abc0f684e70026002426e816d045a08bc083862d0b5a09a42218b4b087e04541848f31050e16540a68831104a2d9c2bf8c08829b1374273859500123cc40b6814d16ce0fc4455414d89ba139c2ca800b180104860188013024204340b682af020e0934315822e825305b40948187031631fa094c16d1912060c6494121806218ac0b6823310fe048447c8129029a057e1d282151a05053609088f9025205b468a84fd19c104a60b6823310fe201407684d30f6904860b6823310fe048444c8805006205ac0af85e311e605340948d5082bf16e40b6823310fe226427384dd11f616440fb857d02bd05ae0908031031a178c0c788fb0b72139c26e816a831f05b4119887f03ee22620c6c16d046621fc44c880511e60534094817b998e08546664177839e0774433854911ed05ae2c88b1082bf37fc10c8eac829b2264402816d11e604a46b58ccb04323532090c14d100a00c415485ef11e604842f288fb08e6139c26e816d0ba60e940af816b11f205dc43f822d049608dc12688290b221ed413b8d9908721c520bbc3a509ce082c10982190b6638ba0b5c3a5012624b443f82131aa5057e1d2814d0062179447d84e70af2057c43f872f042608643da8b731c5d057e0b682330b5a15f447c414d900a00c415485ef11e63324090c12104be0a043f0413f8c5608ca018c03109fa0e9209ac8a30b3a2282098c2011b8104962ce85a11115043e48885a5110d038e0b68d09043237d2036c309088601b2018c0311a91035e10983a480db07b40ca403180da038c77c809309ce16dc0f684e9002600c4155892d020e111406b84ad04d20e3479c80130262041a06bc4e70b6e038c01882ab09c63c342fc403180da038c77c8b0f078a00c2036cef901c6024c27385b709c601b42fc82830aae1af4783406d89ce16dc271806d0556155a036c0e30bd63be404984e70b6e166c0b685d3125a03ac06b81251b8e01b40bd859b001e23843f6883505123c1c6bb86bd10de02fc08780ad190101b609280e31df2139c2db85d300da1fb4144813480db371c27385b7012624b4075859b054219ac3b18697029e02945cd86ad00d9049677c80e30126139c2db859b0026002400785d30ff6201440687c3052a128c144862504ce3c6c09287f1026b2a4c7834125839618e414a86d90de9035e00984e70b6e3be4049892d020e03ac07185eb0b36174c09280d682631114049883a824b05b4007850100be04d206bc0d711fe203445188e1117e1294149811f060210ac0a684250d961a4a06bc125027e035c44781310ff904fe40288990263047c09f40d780260024007842b02621fec3ff82950602035c3124131885604fc335811f0ebe225436583010849038e77c809309ce16dc2cd81ed0026138c2e985f30be20a8c49680eb020e11140988bed061605dc09680e3024a05ac0af88bb11f6202c46f842b0602035c335416b8f861f8409286770faa19ac21580d6824b12e4092415f82ee07b427184e70be23be400985b7012617cc151892d020e11140988bed0616166c2e9848101c6057c092c4bb0946129c09288ae82bf3be427184e70be617c42db82a30026024c4968107088a04c40f68bed0616038c240815f02ee18e4075859b02da174c0b5817b854219ac3b18697029e0294625416b900a1ffc0b587fc81c7024c27384dd0792174407182f10b2d05de0f684e309ce17c477c80130b6e024c2f982a3125a041c222813117da0c2c075859b11fe203448988e1094a057431d825f05021fb4240816b117e0f2407388ef05e2038a0b5c42b06020ebc51086a0827f371c150813e82cb148c292890a827b0c146268dda818f05b441788b7018e214a092c8d90ffe2384215812482633be427184e70be616dc1518093125a17c40b884dd0a7e004c083844502da003c12f82cb026215a41e283d3026b02ec625413183da05b45878f07039212b41c98268825b0a0412f412388fa11fc3f441138c7e18f4484410b89620592081c5f7095e17ca07cc1430e5e03dc3cf406d8fda1f3403687da81c7110419540e1890a12b478c40dd9a5234cc1c18c78818b169413c8130816b0eb46178185180d02862d68b08812b12f4184408f8052009c6c24089898e146415f404f80f2034437d402f85be15cc583402d89da2e3a008c0111a3e0fcc69a401187ea0fe468d400b831635ea002c03104a607cc2b4851d0016013c04784cb098a109c21e8445088200142e6859b031a00bc04a84a3016a05cc184802d0022152c0bb81c3038a16dc5d685730112056c0508113018a25d44cd8989129e04c418080f701af1d7c3658424818b05ec0628ac314222adc15083af060203e469385ff1a550286133826b01c6160406b8134811305640854011805a02d412985cd005e0254251859b011e1104222843d084e14740f98089174616ac07082270022099c29686d9014211e431c80e3025a1d2c3aa8f1b0e3a3c0c14f8963076a2592050c4a30c7202844b38aa3154a11f41da8bef01f23d7415082950c0a283454f80df0baa1cc41408a00814318e414f8f030ec61d9406e81cd0d1a) (ReplayFast.packedGroup 6 0x24c3c5842d02260eac38e84c905721d9c1268251039a1dba0eac0930f161e2416483ab03da137427181a303b207543c6861d0a3a14ec2ae83c107921c942aa87810ef21bdc76c80a507110756290827b0ac21c9c7ae857d0c0102461e9809082df00c4007816f03930f142a480bd1629038e0428d4f01c5063e3c287710f021de40c4c30104c105be2bc8061012608dc16482cf16b60eac2738013031e178c304834d035e05bc3c287890f161dc421681d90392142c3b7824b04a21dd4084876701e303c40c441c981fa17020b7c18f0c12178c0188a410af2018401882b50ba60b2416781af03aa058c0498113046e2d6c01881e703d610b40b781c9110a227c42985a104da0a3c0eb82628393075411b809303d610b408983ab03be07bc2d085bd0e7a1d042bd84a9172a14240ef8163039220f4136828f0d1907260e4852303e7224c1e4888e83df131c009881304a22c920f5c113110e242445081c910a905be0678885113e214c0fb85a102de36b20f3c2c9059e06bc125824d0b8a079c41788530f7205bc0248bf483cf05b411980eb049a092c16482cf035e024c11b81df03d6033c42a816f03cd033e216850b019e17020f5c5c501260b3c1d5816d09c620c44158795085a12640f583a302720f040528f8e83d7058c04981130756138c0f541e7849609342e2816309c6024c08983ab03ce20c44158795085a12645fa81eb8e46012c2aa882310363b641e480a5033a207a0f3c16d03ce1eec0248bfb17e5079e216850b048a033e0678b3c83ab024c08988f911ee226442681c910fe092c12688290b8a1ed4285816f00922ffa0e4c26f03be058c14781f70bfa1afc12d418f80c2024c0c3c4e709ba1642048c4e3078e0244057855482ef1374271853b12161e34469817710ad01860188061162905de042852304c2038e637841718d502460b684e3078e049c2aa4061899e173c048816d00620ad41178b5b075602941c980610332099c13580d30a9202bc071887f11f220a447b8785047e05dc28581c902c60752071c11302da038c0c7888712121e2c3a7818683ab3c040da82110665070e32d86cf0af6032c1c383591729061e0e183a502c6077411d8185030e36b4179820f16d9070e0b681c2831f0eac0e6818f10f2075446e41cd848e05b43ba87890b42142c0ee8bc91c36164c751418f8756063c1e481cd10e622dc0eac5a1039107360ed8301028d07260b681c8831f05b400784e30692063c43b81cd119d063e0b184a1085a131c1d581ed0ba606740ea85e308c60f5c0f385a1110a063c44441e7885a2dc4211847d0e12242c39a85be83ab05b44408901039b16840e4c50b0387386c6eb81830369038e08983ab0ba6204c4188823105e1dbc21685a10942058c07183c9103e063c419819d0bc620aa0cecd7508e21c6a071c81b04fe0c0476540d38726003c27180bd07a61552030c393001e0182048c4c700620ad40484061837e034c05e403180c2133c07180930062173a0c7c47d0c7e147c5698604827f339c1c18c728243024c090406980120f4c1e78068824305b409540e381c61d346a440318c5600c208fc00f01720f1c05f40e38062004c0b6859b01c604346a0810681c7166c0308b5b024200c4273801302da08cc0c783d70e6e0f9c2f7813f01f210740ce81c301c6359c3fb8871023e1f3a0e1c2170fee21c43e7811f1aad06765b482c9141104fe2cd85a702da08cc00787f710e204fc43c854f078e21743ba80b9014e31d209fc7f7052605b40ce8c75015a04fa0cec7f7094a003c05283d1029e21cc349842b06021b2c210418f8b3605b40308b5b033a048209fc0a910ba1dd4159812783ce0722030c12109ce004c0b6813f021a01840938309031e11145a585b3032213f40ca41a789ce004c5a5816d033b13f40c8419589ce11142d9816d00262d2c1848d4303230fdc0c88e0f0832385a0c7c18f0061064620d841d1c15049e030803103da110c093418982da0fdc0c488e6831f07b4093418d9a26085469d416b9a6e085468641278c5e09a2030c121027e03e4009810d006207b4273800909ba05b40308093024e18b413485c317d611041f38f31030200440cd816b1049049e04980f900260434273800909ba05b42af8b570b9e0c2421e83f71e6206040cd816b024e206c4878be6830300240b68670824f05b40cd816b10261e5440d8235042a1a8c1898d2080c3048409f80f900260434273816d0b660604030819b102620c42d08d150402337a030c4e7027e16cc09080f9002604340b6806119e213d4675406189ce04fc2d9812101f2004c08688c5008e060409f812101f2004c0868031031e01640c88127042a1fdc3cf8887102612942178249033a018417e818c832307b41948b2080b3004c39b8bc100b1063e09f8181031e048407c8013021a00c427384dd0612080468484171a1a1cdc2f185910a51063e02384e70b66048407c8013021a00c426e8cdf19a6336c10a87f70f3e221c40984a5085e09240ce85bb0cea3374509818d00c20c24389859119b2178c39b418d8fee05b4007877506a62174159854f03ca02ec0e4418189ce04fc2d9812101f2004c086800902fe05ac035818d19a2004c08680f902d6011c27385b3030a060469c8d0f042a1fdc3cf8887085e0674525873f040617020c6c013027e))) (q (ReplayFast.packedGroup 6 0x26c1348159080e10ec0358569018e114c2f181690aaa0de4057809d0102063c02688d1019e232204dc4e709c612c425b85f880cb00c41648a3b00d20b3c0d7804703da139c271861d0246040c58a82690ad200242718555015e019409e8c01063a0cc4042c43b1bd501a616480310586139c2718069096212dc12f85f880d300c4023801300d202141258109058605b40ad80d10335021616784e301aa02bc05881b280d30024009824b0212139c04985b305920b3c0d782c3008e00c4007809900d212d40ad807f00c2140c0668c650402313a03fc1ed0fb901a6007800905920b3c0d780990586011c01881ed09c601a41be816908be055a034c30b001e002416482cf035e026427380930b6600c40b680610a06033462984ff18d1011e01881ed0026002400784c7008e043c1e283cb07a60f3c042806901360b0c16481231ae6187404e811300c201fc5498b2480ff00240338b5b00fd026e087856709c60f1402380310202026c30681388137043c2b383d300120f3c03480671e5e02141e584e3001e0f140238b5b0062139c2f982a7025a05c404d806100ff01fc02686ab17a90406087856707a600241e7806900ce3cbc04283cb09ba0bec271800f078a0d2402384cf098e07b427484e7002604042f884151e7104061e98009079e019c1e583c516b6003c6bb809d00fe01343558c0080d3043c04283cb07a6011c01881ed024a05040808d770c3a0a2403080090796003c1e9809d079e0f145ad84e702da04ac2688069009a16bc07180cd18da2f640c58c4e8203050408783d30796011c01884e70012003c27185f30be20a9c09681710e62026c030810109a216dc0668c65189e080c6384141824a043c271800f07960f141a48047098e07b427484e7002605b40a085f11e7204ac0348b64828304940878567008e00c430684e3078a04e67758266824b021408783cf07a60f2c1e2804716b607b4273800902da003c16782c90126093412881af0b5e033404e804d024618740898061189e314c0c28c6c82470b24161814a810b158c087407f810a1eba030c07f00c2210a089c1ed09ce138c0a0860d050217ca087c047098e00c427185530aa20e4c54d40e382da0ab452c40cd819a043c47c40cd824a23fc2cf887e81970ab433940918122242428688b88123142c28788b6808f18ac02340878a1603fa042c7b50f4e06243cc4049809204e2040c4dd09c614ec0308c5d01021f2406f87988103138c00783490102316c291833711b9020e4178523101d018603f80610f91020646589010a46317203fc083010201fa041c76b010a1f5a03fc77d00c3020c043877080bb05b40f8805d032d0136414880f1046062440d404780620ad40078091039200c406680610126013448481cd05920b3c0238855035e06b428e807f08d5011e0308093009a24240e68031056a024407188d1008e0f2459e88b901960fac13f40e3810a148c235404d839a058c0308093022600c415a809105920b3c26783ab03da004c004800f01c61cb42bd817d009a0d3c0a380a507260f540b38149085a1cdc22e85e3035e02740a0812303a9052603081cd01c61cb40be804d028e02940b3803101a60e4c1a7857b02c6024c08982b5012205bc16482cf16b6133c1d58009001e05940bb807f013a05240d188dd03b212840ce4177869e058c0f684dd09c61ce40d6861d02ee11f40eac4c10942211c46e80850291059e16482cf11ee052403f8085035a21320b2c1ed085a10cc20788e2828f2c54018404d81c607340308031056a024416482cf008e013442188cf035e06b428e807f08d603360528b14809b1cb40be87250dee0eac27183c10792155476c80a5009a032c0b28828819700240b681d4809b0b2416781db0196033403f804d035a20fa023c7271eba1cb40be81cd00620ad4048816f00c20b241d581ed02da138c2e981d7028e0f041e485551db2029406580cd00fe0204023819b02821f1402687d482cb208c1c4881a828f068c0f6800909ba003c27188cf013a14ec30e88d30a4209ec18d86050fae11cc0b388ca81c7073401882b5012205bc03082c9059e07b407188f7167a2e54284851d115e06bc30e83c9109a059446440e3839a00c415a84c7012205bc03082c9059e133c21680e3028e079c0d781ad0a3a2eec5ca88ce83cf214c4218b3d0792142441f414785920eac0f681d7028e2cf45ca85610a12147430e88d3079222ea0a3c3ab001205b427188cf07820f242aa88dd116e3b6418080a5028e20bc0eac25100ce066a071c1cd00c2024c0898031056a02440b782c9059e038c0ea834f05920b3c0f681d9172a147c28e81af0c3a215a0ecc2c9059e137427188531202310c0d741d5869e07b400484dd001e138c0d18085013a14ec30e816518b9038e1a7816316b60eac0f684e70026002426e800f09c6112424c8471069a2d5426086cd03aa068c042809d0a76098430e80e302ca0b841ae41d583da075428e81af0c3a214c28f885683ab11c426783ab03da2e5442981ad00fe0d741ad82e1066e102c46e88eb07860b8c45b41cd80c2024c0898031056a131c048816f05920b3c26783ab09ba138c2e987850f121e2c21681d50ee206bc0d6851d177614dc3be85e30f0e126423881cd0e5a0edc1f0855b057a1dcc2848ed90a9e10d4052819c839b) (q (ReplayFast.packedGroup 6 0x249c04e4209988a21e20fdcbc1060e00c402d888f112a07ec0788301113107ee273801303eb0ffc1f341b1836220f20f7c32b06ce3c4a0f5c3cb0aa1061e00784e30786061a0f3c03103da12b423341e589fe07320ecc4e700262d2c0ebc205020d06760b6819c83ab16bc32185b68233047408c824d036506166058c33030a2ff20d3c3cf04d105961c7816481b3069c06c41b381b604320d7c0311849069e1fe8323035e3bf417b40d981b20cf40d98117072a069a06cc4d709be0e5c39d408d84d210f4368405583e20f34046805501b106ae1e681aa839b388c1ef8d56839310142b783e283670cf408b8346835f001c0208f30835b0d941af41a787ca09a20cec56f1701062e0ce8e3a830713e46db40b5816a0eb40c1818b1c0d02262578088822f116c08b41a586d60d84134419d89ea38da0cdc4f51d7104ae0958e7a8307060c1d6419789f23ae2040cc39010232020cac1e51da5064e03e8b2316920e7c24280bf02a211920c6c4dd09b6136426b8ada8313183c30584f2830f383421d826883030b0c0ac417d80822d820bdc0311e6905de32686550dd21b7452b416f832605e20b3ccd91a8a3e446434165873a09a2093c4f9199d010609380411b15049e020812709e237320adcdd909ea37820aacb751f1905061cd8268827b3a7c27a8ea88083049c2788201040e38b201bc037008204f201bc14118e600dc5ed4141807a00ec0a0414b86460c220a4c155096a0c2a0a3c1471d3a11447454147889a113c74a414180662f8a09ec03b006a2f7a09dce911ab9049e65681270402363209cc7290d0e1c2a098c0271b1904b627a8e3a825713e46f94127995a3882092c4f51cfd048e26c84d71f3618ac34d8b78822f115c13441138b22165c21e8ac0821f12d41024105855a2b52063c429018d0316082817a8073128c062401f803e00e2082c0eb1aa1040e03b8f8080c30a840304101855a171a067c02b05d9029e12588d6813f12145f6409b81b6286204cc00d038a02fa03dc4f700f5025e256834081230ac4155810480b3016460c4081834a329203fc15d02c21e4a034c00900ce0a1a032cf3d1bd50186255814e80b3024413f404d8ff21ddc053885e808f05b4093403183da05b40188047009a01fc134810100b21114220843d00c20c24156822f0017170c0054061820201fc01881ed09ce004c27182050212140c7bc8081073e3dfa02cc031009a1d340418101008e07b403f82690026019402c84430876135459285031ef201a4160848900c10196018804d0e9a020c080804703da01fc13484e7002613742718065030e183451d8595087e0814084839f0a063dfa032c4e7002613740408109013610fc356858e80b300c4026874d0106040402381ed00fe09a402c808101363cf4356828100c9020627185031dd6055a032c059061200c4026874d0106040402381ed00fe09a4273801309c617cc2fb82b50a062c542318b25022a026c0678b23087e0a1c09d809706de05342b4809e80b3040403f803103da139c271805900ca17cc2fb8b15073e118a032c059061200c4026874d0106040402381ed00fe09a427484e70026002426e800f09c60a9c7bc8f3f02e205645928115073e02c421f8287157a02642f882d1029a151c29f809e80b300c43568059061200c4026874d0106040402381ed00fe09a400484dd0206111c7988065022a0a1c600814d0102204c0fb88168207040402381ed00fe09a401884e70026002426e84e3087e104408482fb0a0603842fc4101808e07b403f8269009a00c4273801307ce2d2c21e874d0106042428180cd1a8d03c60988e87040e3682068c2b5088a16b4592400b830205b40cd800909ba3cc4600808102620344455800b104903460b68b67180635ec18a881a80d3138c27380310a0601fc7bc85f902aa011c0f6826909d2004c59883991e71019602381ed00fe09a421f804d0062020c03287e101ce238a032c1a70329018627385b300c2019403440cf801e138c0df8932818f11bc301409f863a04f204dc30b0026042426a8445087e0454143814d0f8a039c412408382da146a03fc03109ce138c25884b7013617c402cc2a71e19013602682c90586011c01881ed1476026c134811702ad013604982c9059e0b0c0238031002600240268a3b01362c94125807f00b201ac041845901b20276600808586621dbc34f87948107024c01882c300260b2451d809b164a092c02c800900d60c24026807f03da3cf46008083183a1e52041c00b0f4e037c3ea400b82da002c1f8408182da243c199881a80b307b416480311476026c023826908763cf402c8093009a01fc040809f1bbd0206004843b0592137417f83751c1101fe27384dd0c121642034c40311c501960788c1e80c3004c08484e70b6605b43da87bb0f621e7c0c8857f0b423b3476784190319013602682c903da3cf2026c04d00d2011c018806103da12d41348085059207b430e84b504d2109c00482cf035e01ac2b4806506e202c44934065812608dc41887c5106609fc18e86de80c3011c0f68031009a12d4134806905920b3c0d780930586139c00484dd001e165421d815900d602c42b4809900fe018462e8bd50662020c40f404d801201a416482cf035e024c11b82c3008e00c40f684e709ba003c271830b147601942bc85910b2a) (ReplayFast.packedGroup 6 0x165400840818776142407f4065887a170c0088896801707b42738beb0b66024c25e800a80b307b401884650096004c00f8205008e374402d816d0466016409f889b10e22264062819102d608542278d3c80b31cbc07c87b480972ee401f4047803e00e40098046807f007c009803f00b2131c54d8107074a00e401f805907220f0c1e3801f1ba200c402d81550096084c0f2887080b30e940188039007e153c00f8dd100b6139c0098059096a041c0aa80b30b6e04fc5c18d4880b30e9401c803f0a9e007c6e881ed002605b41d48065040a0c2452d8233097a02cc06688e6807f007c01c8013074a00fc023c10f020d00fe0188039003e00fc02380591ba2084c0f384e7002605b45e3809d0f6e2204479823301de019425a880680cf226407787fa80cb07b427383a9012a16ba02cc03903ce00c402d813f035a226a023c03f0072079c00f81ed09ce004c5ce80ad159e2cc41f48047027e067a023c03903da00fc5ce8acf16620e9400f80ad007212cc58a8dd103da0c2405984bd18620b24032403f8072007c6e88031098e0f1c1e1803f008e02b402c80a1009602cc1d2404b8012019c018805b0026003c09f8be50f46223c025877680b3007c01c83c700120f0c03383c5050e021402c404780720f142718552807f00e41e284e3162a154a00fc01f007200fc1c681ed02820e94221830909fe355a01fc0390062011c01f8069941e073201fc3a1072200fa023c0310072139c0098bc7033d007e6e88039003e079c1008068807f07b413483a908860c2200fc047074a374401c803103da002426e800f09c601b4040834b069e00fc12c8ca91cc201cc0448269087e110c1848f31039a371407a801f027e04543f24089873600e201fc039008e01b4040803100b607b444d8141008e1b641d28dd10062016c00484dd087e110c22283091132225c798888f11420f6471a863d194239041738073007e0c3c05186b10e86031a040c4ad010101b601881ed001e138c263846516a9011e01c803103da139c0098b4b008e09a4532838d08cd01a66e8803100b63d7c6ce8d9108a2226a023c4e700262b9201ccdd1006200e402382011ebd011e6f18d3e807300e4018805b001e138c44a806d069205a4023885f011202041b1836100d206c2044c06d001e138c0b48047095e155a040c03103da139c0098465169609a2034c1a30616003c271834906c60f341b083c9031e02ac040404789c6003c0368169069200c402d8895007205b45f081e3107a01a4009800f0062016c0048c110ff607b427384af056611940238b4b0eee0db40d280a9010101a6018805b1132004c007800909c601b40b48c110ff63744273806910e216dc08680f702bd01b6018805b112a00e40f684e70026002400780910ff60224233806d095e226445180b500d221c42db810d01ee169406e40b5811207b40188467095e358a044c0130122139c1a68089021a02d40348d62816b02d4018805b112a226400984e7069a226c1858a370602223c01c809101120434126800f00121fec0b685ad114203b45f085f50d7a2e6c3bb889f102e02a4094850b036903b605a80390062016c44a88990026139c1a6889b061628dc180888f088607b427185550c62069a05ac03900260244273834d01120434126816d14b608bc1578d62812300c402d80b51136299404e403989c600e405680910aad02d601881ed0962119a048c01302da138c0488bbc815b004c58a810680d305b42718be11db21af42a8403980d200c402d81ed0026002400784e302a60f5c0d580b50f461fec056889b08ce12bc44c88a301de10bc2ab8155007221c2056c013001e00c402d81ab00121fec44a80ed10be02b46548c7b08a2327a076c013001e00c402d81ab00121fec0aa887101da06b60188cf919921144682415582da055209fcdd10062332412c8d04816b02d40a983d700d200c40f684e7002605b4271834d0616119c0e684af1ac62f8476c85510d7a06b427f813e835b004c004800f11b221ec47087af085e00e205ac153035601a46e8803103da05b427181ad08ce12bc1d280b5016506b653281528357139c0098cb50699054e03484e301122c547758152811300c4234805b011203520cfc03100b611a406ac89b013b00c404e8d6f1ac9027661180311ae1022601884691ba2022412c8e571cc23414654844d028a201a044c3a5006211a46e8816d1ab635946648d5918f6112c10988db100e22040568b7510d101a60448069013902d65ba8f8d0aad0276018800f09c60c2c0b481ed08ca12bc26284c70692358c2a881e903dd022600784e30692002404e806702d207b4018806908ca131c04481f101aa0dbc257845281671cbc10980f912ed02760448031001e138c034816903da1194257816d033e155a044c031001e138c034816903da11942578349001201ac04481ab1ac50226042800900d600c400784e300d2004c0b481ed08ca12c4083830b08920224059832d1ba200c40b68dc51856301c5f48b4118590226271800f011205a2034c4e3001e05a41a4803100b607b4004816d08b6027413481ad099a0f34183806700d202141968dc5016a205a04ec4e7002607d45e083070062138c007816908b607640fd81cd099e37442738013001205b41f3843d03ee08241198b750b5e0abc116824b00d6)))) (q (q (ReplayFast.packedGroup 6 0x2e2a030c009160d01760048b4680b3002432940178012005a026c00909d5012e0be81ae8093002416c84ef160d011e004853c808b00245c9403f976a036c6064039801213b42b582db160d00c634e86f2803f00242b982df01b61904115858d16ee16dc27584af0bda2a72009c1c901f6052c04f830a802315bc06d8c0d0a71003e2b98c0e801709a45a88ed68013002427c83a4801300246e880311aba09647344009801600c402d81ed09ce004c00780390022007c3188633007e034c1348009113e151c05f80d115f50026018805b0072139c00881ed003e18c4005803f01a609a45f58897084e21c442f82970b3602946e880130012003c271855903a615541cf81e711360e941098175102e01143bb80b103e21fec24f814f008e1a4c0498f290c8a2282022c03100b600444388dd1001600fc27185590aaa0e7c273803903da007c31880d304d22fac0f383a50426226c31f88970b36058c1df80c7113100fe6e8803100b60044438800b037e00e400f86330c62139c57d809304ce09ac0248549113e18fc01f8045015e1ddc0b18541102e08ec324820f07490126018805b001600fc057877703da00e400f863109ce00443198afb0026034413480450a9e225444c84a10a92227c1d880a50d9e070c1c481f2807f00c402d801f0a9e225444c84a1007218c427380110c662bec438800b014a07b40098009001e1fec14c80f7029e1a543678389111e11041e88268803f00443e88038802300c402d801f0022228200fc0390062016c2d6803f1145004600880390062016c27385b90b5e007c2a7854710be074c44f401f8072139c2dc85af0c660044005803100b605b40078049003e08b405f824b0a92205c0ee889e809300c402d88950072139c2dc85af0c62226421680110b36002c05281ed0026003c07582230096223c0248045020e0f4422182688093072c0b6885f039e066440b4045801600c402d8549015e227c0ef8776802300e42cd803100b6004c004800f008a228c2d688991142004408085030f46088c024854f0a92225444f83b101fe142c0ca88168093140c075842d007218c42cd800b014a00c402d81ed01a609a402488950096223c5e0846503260352025c4a106020e2433d84248093058428180eb0c7a00e42cd800b0062016c1cf85470162079c44f877711360efc04080c7111e10ec44b40118062016c01c8045114616b44508899085a002c34586330c6207b42738013001e004449681070092034c05c826900ba2d2c21f8443022a053440b40498072166c005803100b6003c2a78549112a02ec44f805d0762205c2df850b01f90046009800f0062016c00487fb0072011445185ad114218f444c859b001602946e88237049a092c3d18011102e012414e885f0a9e152444a889f0762021a024c4a502ba053c50981ff0d1d011601c84e70c3e16bc01fc00b0062016c01f885f038e00e42cd80a5002600240078093125a226407584a3008a05443fd82a11f55011630f800b006207b42738013001e138c022834d07ce119c21e8165069207ac08b404580161a2c018805b03da05b4232889b169204ca01fc61f0072002c018805b03da004c004816d001e138c0db80d30aae154c1cf83a703ce09a444d803f097a04840468445087a170c44c881700d61e8c44b845507b2061201fc03909ce16ba01cc00b1ba200c402d81ed09ce004c271803906e6228c024885f14aa034c2ab829f04d20e7c058842703ce1ddc44d816303a20114438808311322f1c11b80930dfe228409a803e809300e40058dd10062016c273801302da0ac402480eb0466055c43884b104262264345834d03210126018805b0072002c05b8895015e1ddc1d980a500260024007804b01c6020c06587a30126205c45081db0091012e018805b10e20116018805b00720dcc45188990b4a352201ccdd10062016c0f684e7002605b402288a30096100415984c5095e2c8444c803914b60d344388191042a3522025c03100b601144518013001e00243fd800b1ba207b442f80bf0172047c1cf83a70a8e2e740f38b090c6a227c213889b10e20b0c16281d3093e035c023c03100b621c442f829d001602946e880130012003c0a786930d2a199c35381b9041a05d440b805d1e2e32743d140458026003c018805b001607b40b6861f008a011c4388233009602fc08f83a704d2226408384450269012e018805b02da0114023887114b608ca023c03100b6169444c40458026003c018805b00121fec15084ab001602946e8816d1e061d8c34b806101d608cc06b8870807f18f410181fd04c500e6009816d0e3208ca00fc16d0466139c28182ad0b5e024c116400b807e00e41cd803f003e00e4018805b09ce004c00484dd001e081403f804b00160f5c53283e70892025c0c382fb009a22643fd88930022223c25283b5003e00c402d8009001e004c3d1842f008e37441d28cf718ea332467a8b6f008a01cc17286510c9a1ac43408743025e11fc5b8404d8062012c034400b8096004c00f82050062016c00580690023004c004800f00ce1e8a005c16d008e00e400f8013040a012c0f6803f00da09a402c800b16ea0554271800f006211941a5805b027e217c0088369174a013463a40118012003c00987a30b36139c26e80650b5e22842a3889f03a602044478187112e) (q (ReplayFast.packedGroup 6 0x104091818904ae1acc085806919c60c2c086838104161b945e64069811e3e4202fc029089a013400082db00c600bc015817b0246095c02f8cf31f223262033cd1100ca344a02fc2db0056018c01282031a0201947778cfe805f01340318029089a000416d817b0246095c67a8c9b02623e42014c04d1dfe000416d802f1b6a372c27c8d8700c605ec7cd81230016095c0c486b3089200a40b3402f809a3bfc00082db012a05ec7cd862b0246002c0c486b30892017c017802b1dde0634709405f80c6095c000805f005632847c88cfa80bf095c0008d1b1972009c7c8404d80be01340c5806b1b9a01dc033835507e60cea033c2db0ada019c6cb404d80be062c015844d00ee0c2418680f3009a080439580619d4213d4756404d8a2e0b6c2bc856d00ce01340518f7080bf000472f80011cb1012e0158d8a807f00040cd8ebc805f065c702401b80ee00fa000c68b0001004e03f8d14801f0d5c770865e80032ee4009801b000200bc0078cc2805f017c009c01b005e004c000801b001e3952009c01b002600be06c830906160e541904013803600bc06d80390096004c00080691cad00be00d803900c21adc01780698ba6016c2cd80011c4a393c7298cf904b216ec0a2814b0292172c50b40618002012c72b401b80022ee400d8e7700c2021c749406197720b6c2b9806902fa0184747408797723a3202fc0011465006e0008f948023311c63380231b65000602580010616004400783810ae60cd401c80291ec2017c0138dba801f15cc16d8013010e003a000c0110002245401481308003000401780111876305400e8d8c8003006c48a800119160004008802b197a13d465d401b8002004400d802717b901fe27a8d0e80030044000802719be13d466d400180220004013806a8003026c0ad80111b36000403f409b804e004203fc335042e00e40a2803f84b200fa035cdad09ea369a01fc4510d0900be7cd806a8023012c017803f002201fc04d8cb718ee31f418580771daa11441c08b52813701d401e80130ade0b6c03384f91cf6027c74f407f80fe00bc0b98201126101fe01f80130ade00bc16d806700ea00f410084f91b6e027c6e9406b81b624540a581d70232060408e403f805e13e46ea403784ce06f40b7402f809600bc19a82db006e15cc185817d06120e0402680390a9a16dc2d7822108821744009803f00d6017c6558069001232c2035c3090ae60c2c16d817d009a15342d784410b6e08842e88013197e01a40048cc4807f15cc18582db02fa01342a685af061211042db82210ba2004c1868381007e01d4035807f1d02345c6d7803b014901fe03a8335001e00e42b9817d06160e0401f83d708a23ba401d8d0700d20024688406b8ae60cd418582db02fa01342a685af061211042db82210ba2004c01f811b007205241c0805f00d6016c03a8d231b8a00ec0a280c301be2532035c17d00d20024736405f88a2196412c86eb0d5e19b45e14037806e329c6518037805e01ac050807f0066027401b8c27122a049201bcc27043e0c2c1c08309061a00fc26f809b01b600dc27a834f06ae0d546328ea9044a0e840d4805f03ad027601d809c814301ac050807f006613d460d89151c7502860358033007600bc03f80a100223dca050c4f51a060c24185830d070200dc1a7835706aa028401f84df0616026c60d8c5f043e3bfc11283a1001606a40ac853f0366121c246867e814313d46ee82031da101ae0358fad00fd01ae035807f0142004c09640a389ea39aa035c02f00fe028c03a856f013e13d40358e6a81473eb4050c4f51cde080c6cd405f80be30d201bc6d705d500be025802f006e323c6488c7f0026080c64a408780820c2c0a58086806f02842b9803f005e00dc19a830b00720e040514037807600dc48a8ce2814701d477484511be100be050802f191e325c2b9803f18e60c2c6a5838101c900be05080a3005d029632a8ee90dba112451180ce814715cc01f82db001e0104174830b1a960e04051803b00ca33b2051c0751dd211440048e1e805f01d40508573007e028c667803b013e00bc6c440a38142081c03a8573007e33bc01d809f005e3872050cdef09ea01fa028c3810cb100d601a805080ff01fc0098dd480ff01fc0088dd480ff0b7c6f48dd5033a328c71b80a100fe398a050cca3007633f204fc2e902ed014608880508007000c710409d89ea345204bc0411e6d01be0378c5a8007195437783570006197a04ac4f915ad024e76e86f2812300f46bf4089969a193a042cbb91b1d020e015802318ad00e66ac80851a7e020c09d803919923e0c6b2808908961a2c6be8c7b00760236013870e8113052c16c8d5b0ae6004c185817d010f07542a6804c810b34fc01c8d530406011c6b040839a9604ec0318f82807335547a9803880e7145c3158f688073355c6ac80391a9604ec0428d3e807301cc09d80831a7e0f5c2348d590072277c02d8d67039a227410180651af100e601c88a6810734fc09d8d4b1ab2020c6ab80858056018c664868b1afa31ec01d86f906aa357a041cd4b1a7e355c33788a6810300cc03a870e80db0ddc036407f86aa37da039cd5b1aaa04ec7a980731aae01a46af407380e601040044073801e355a036cb51061501ae16f819c80d30ba4007402f82fa0026004802e80cf00245c040658012) (ReplayFast.packedGroup 5 0x1772003c0071c4e00bc003804b00722bf41058e611c9a09640fc801b0d62050c37680510131001e3458007006e00bc06482011c41001e025802f15fa082c0038e3f1c46392c2258d5700ee0f7c00d81f902861ac404c86ed0dc5001e0258f63005e00e457e820b0082001c026844f0116096420b841903f21ac4376870307ba0fb417f834f020633e45ae8e54809b2bf40178fb503c100de6c7804b15fa082c6ce80391b1600dc282808a809700bc01fc1c515fa0e7c28c85b114aa0412007c00f1c4d00f603b806e805f1a2c0178d8f00770804711402f805e364c1008e26805f00ac2ee8039006e2bf45ae820b005e010c20c803b089e022c7d18b9880773dec72b40379b3a362c57e8b5d04162efc668402f840233ca015c1c100fa0e7c0e28b23017a01540bc401785be036c00b402984563d2c0158028802f01f400b402b80ae0422014c573067d004e2258080801f00041008d92801700e448a800f00163892007c00f00163e1a007c00b001e379c719802519f2018c344400f80160004726400b922a1a2c000800b005200bc0a3800f0026021c03b82db005600dc01d872106121c2c186865501e600fc01e8bc4807f37fc0328dfc807700ac65780770122380201bc077196e380c01e8088802700046fc80011d2d003e0058001005e051c0148077009a003c03180131906334c01d804b0e1d004e031807705b600ac009872106121c3c18680f3006e32cc0328cb0806f0b6c01d806680270b6c65b8d171f121c144868a391d560194757400f801600a4017804d0002051c03b805f06121c2c186832900d632bc079802b1f1204f4390800f0a2201842768013043e089401b8615007e319427a8c6080bf3ac427a8ea4809b0004713402f8052002c0178fa1061500be01780011b2500be03b802f08a20964185830907020c3432e86e70dd61b4c34180cf01ce04ba01fc1a900da14fa017c0011cc100a6000800b0e2200a4095802f00ee08046dd8c851b0a0c2c3858381081203a4580402f80ee00046da8cb91c0a00f404640298002002c38884690052062c64d80630e1633d43438dc50e5100a60008ebf197239e412c803f00c6052468d814500b62852005c04d00020b6c014805f005e01a40bd812304ae0b6c0bd8eff1f36002c0c486b3021601fc043cd831b4d01fe064802500fe04341058f6d03f101fe0938cda80d300bc02f81831b0900be02f8029089a013400082db00c600bc0bd812304ae01a46698139190501a60128cd080bf01a4015805f012a013477f82db040205ec3158eef031a37f2034c05f012a00a40268df3012a32442268eff00020b6c0bd8f9b0016))) (q (ReplayFast.packedGroup 4 0x1400180db00823d940088707001233cc6a9817f1c56010c010803080073d9400280110ae60b7c00b8f3b0e0e001c679817f1c4a000c62a807900ba016400c8c131c420c4c10380531c5a198c03283e70daa24a47154003800a004400b8f6519e6010c0038e251e7615cc01180710006001c712807100461c1c0bf85730092024c71540178052005c00f40158cc600d2008c005000217742bb4007807e00aa002c68b000a010400a800702f600442838015008205ec0dd4011800a001c04b80f10082001c00a817b0a29001600880071c8213ec039802b000e001401240118056001c008801b000a00940dd8506804b1c1c57e81c50a2615c409b8b0f0c562a4c17a8611074e17c423184cb03a900160e2870715fa0014003401b8022001c7118073037500162b684ed0c1200bc58785910ac60012008c0110056001c01c85771b1e2d7467b801b004a38c200dc0470406391a008c02b000e3cec00d8513002200e42ee8571026e01140e28afd0e0e2d74587862b0aca2a4c17a8f4f0c22013c35985f3010603840b88f4906062c9a008c0070036144c01581c515fa1c1c7ad80390bbe15c409b8b5d161e18ac024856515260bd40d08611009e1acc2f9803d0022112407080a7175600b43de402f8ada13b430481128037001c0e285171ece) (q (ReplayFast.packedGroup 3 0x246408009177200e4003805b0016096400084690dfe00340318fb6801b00e40a48a15028a3342005c009000e3672004c03b04023264000800f040200245dc800b1826389400e80128013001c1008bb91d2a002c61480011d3a00346b640078012388c0048c991772389400080071826389c6c58039001b00747ba40098402363c64080011b2600246c680851b22002c03a8bf5187600cc32a86dd082636643378f251b2d002610080471b99001e5dc800a80073d940088137000a000c00680db1e7600240038335007201dc0e287070df633cc62a817f0182010c013804f0c96005460940079eca001c71240099e76) (ReplayFast.packedGroup 2 0x1000a002c1934001800e00040018e2304020022003c07b000e00046f2400b89fe0254005868b1f4d001e0008fa88007000c0034005800a001a005cc8d000e3602004c0011b1d001e0038f3b04023d8c003c0091b1e001c0048d8a800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23710 : (runProg 6 (evenMask 217) (s23710,get4 s23710 0) p23710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h10 h21 h26 h50 h51 h57 h67 h77 h82 h85 h89 h107 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u90 := (R u26 Z1307 26)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s23710 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4226,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 (R u10 Z1315 10) 26),Z5173,(R u26 (R u10 Z1315 10) 26),(R u26 (R u10 Z1315 10) 26)⟩,⟨Z2167,(R Z6803 u82 82),Z2167,Z2167⟩,⟨Z3180,(R Z7586 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z261,Z4494,Z261,Z261⟩,⟨(R u96 Z1548 96),Z5476,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3445,(R Z7696 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z544,Z4694,Z544,Z544⟩,⟨Z1770,Z5748,Z1770,Z1770⟩,⟨(R u51 Z2633 51),(R (R Z7340 u21 21) u85 85),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3703⟩,⟨⟨Z991,(R Z5006 u107 107),Z991,Z991⟩,⟨Z1977,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1977,Z1977⟩,⟨(R u26 Z2965 26),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u26 Z2965 26),(R u26 Z2965 26)⟩,Z4018⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4280,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1395,Z5309,Z1395,Z1395⟩,⟨Z2211,(R Z6830 u89 89),Z2211,Z2211⟩,⟨(R Z3232 u55 55),(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z298,Z4542,Z298,Z298⟩,⟨(R u32 Z1582 32),Z5537,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3512,(R (R Z7720 u89 89) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z622,Z4763,Z622,Z622⟩,⟨Z1845,Z5810,Z1845,Z1845⟩,⟨Z2749,Z7360,Z2749,Z2749⟩,Z3764⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5035,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u119 Z2020 119),(R (R Z6476 u21 21) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3009,(R (R Z7513 u82 82) u89 89),Z3009,Z3009⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4332,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 (R u26 Z1424 26) 32),Z5381,(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨(R u112 Z2285 112),(R Z6946 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7653 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z353,Z4588,Z353,Z353⟩,⟨(R u96 Z1643 96),Z5679,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R Z7146 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,Z7769,Z3591,Z3591⟩⟩,⟨⟨(R Z723 u74 74),Z4912,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1899,(R Z5859 u107 107),Z1899,Z1899⟩,⟨Z2786,(R (R (R Z7400 u77 77) u82 82) u89 89),Z2786,Z2786⟩,Z3864⟩,⟨⟨Z1191,Z5081,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z6641,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3078,(R Z7536 u82 82),Z3078,Z3078⟩,Z4120⟩⟩,⟨⟨⟨Z186,Z4384,Z186,Z186⟩,⟨(R (R Z1514 u85 85) u89 89),Z5445,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2342,(R (R Z6986 u89 89) u116 116),Z2342,Z2342⟩,⟨Z3341,(R (R Z7672 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u10 Z472 10),Z4646,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z7321 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4962,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1953,(R (R Z6056 u21 21) u85 85),Z1953,Z1953⟩,⟨Z2866,(R (R (R Z7431 u21 21) u77 77) u85 85),Z2866,Z2866⟩,Z3884⟩,⟨⟨Z1224,Z5138,Z1224,Z1224⟩,⟨Z2116,(R Z6765 u82 82),Z2116,Z2116⟩,⟨Z3132,(R Z7566 u82 82),Z3132,Z3132⟩,(R Z4166 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1329 26),Z5189,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2179,Z6809,Z2179,Z2179⟩,⟨Z3189,Z7594,Z3189,Z3189⟩⟩,⟨⟨Z277,Z4506,Z277,Z277⟩,⟨(R u96 Z1561 96),Z5483,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3451,(R Z7703 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4710,(R (R Z562 u67 67) u107 107),(R (R Z562 u67 67) u107 107)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),Z5760,(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨Z2645,(R Z7344 u89 89),Z2645,Z2645⟩,Z3716⟩,⟨⟨Z1001,Z5014,Z1001,Z1001⟩,⟨(R Z2002 u55 55),(R Z6373 u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2983,(R Z7496 u82 82),Z2983,Z2983⟩,Z4034⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4290 u107 107),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1405,Z5331,Z1405,Z1405⟩,⟨(R u48 Z2243 48),(R Z6838 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3236 u55 55),(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z309,Z4558,Z309,Z309⟩,⟨(R u96 Z1602 96),Z5567,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3543,(R Z7725 u89 89),Z3543,Z3543⟩⟩,⟨⟨Z634,Z4848,Z634,Z634⟩,⟨Z1853,(R Z5817 u107 107),Z1853,Z1853⟩,⟨Z2768,Z7368,Z2768,Z2768⟩,Z3829⟩,⟨⟨Z1137,Z5041,Z1137,Z1137⟩,⟨Z2025,(R Z6525 u89 89),Z2025,Z2025⟩,⟨Z3026,(R (R Z7517 u82 82) u89 89),Z3026,Z3026⟩,Z4084⟩⟩,⟨⟨⟨Z158,Z4342,Z158,Z158⟩,⟨(R u32 Z1432 32),Z5385,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,(R (R Z6953 u82 82) u116 116),Z2295,Z2295⟩,⟨Z3317,(R (R Z7658 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z375,(R Z4598 u107 107),Z375,Z375⟩,⟨(R u96 Z1648 96),Z5691,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7295 u21 21) u77 77) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,Z7781,Z3616,Z3616⟩⟩,⟨⟨Z743,Z4919,Z743,Z743⟩,⟨Z1920,Z5865,Z1920,Z1920⟩,⟨(R u119 Z2822 119),(R (R Z7410 u77 77) u82 82),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3870⟩,⟨⟨(R Z1195 u85 85),Z5092,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),(R Z6665 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3094,(R Z7545 u82 82),Z3094,Z3094⟩,Z4130⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4402,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5454,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R Z2346 u77 77),Z7007,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3395,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u26 (R u10 Z479 10) 26),Z4656,(R u26 (R u10 Z479 10) 26),(R u26 (R u10 Z479 10) 26)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5724,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2520 113),Z7325,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4973 u107 107),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1957,(R Z6112 u77 77),Z1957,Z1957⟩,⟨(R Z2892 u116 116),(R (R Z7441 u77 77) u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3976⟩,⟨⟨(R u96 Z1236 96),Z5143,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2134,Z6769,Z2134,Z2134⟩,⟨Z3138,(R (R (R Z7572 u21 21) u85 85) u116 116),Z3138,Z3138⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4258,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1373,Z5251,Z1373,Z1373⟩,⟨(R Z2186 u74 74),Z6816,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3193,Z7605,Z3193,Z3193⟩⟩,⟨⟨Z288,Z4516,Z288,Z288⟩,⟨(R u32 Z1574 32),Z5493,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z7097,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3462,(R Z7709 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u10 Z567 10),Z4726,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7348 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3735⟩,⟨⟨Z1015,Z5020,Z1015,Z1015⟩,⟨(R u119 Z2009 119),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2994 u90 90),(R (R (R Z7504 u21 21) u82 82) u85 85),(R Z2994 u90 90),(R Z2994 u90 90)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4302,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1409 u89 89),(R Z5357 u107 107),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2253 48),(R Z6850 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u119 Z3254 119),(R (R Z7643 u21 21) u85 85),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z335,(R Z4568 u107 107),Z335,Z335⟩,⟨(R u96 Z1606 96),Z5653,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R Z7123 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3560,(R Z7732 u89 89),Z3560,Z3560⟩⟩,⟨⟨(R Z644 u9 9),Z4900,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1869 u116 116),Z5837,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2774,Z7374,Z2774,Z2774⟩,Z3848⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5049,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2038 48),Z6565,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3047 u115 115),(R Z7522 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4094⟩⟩,⟨⟨⟨Z162,Z4352,Z162,Z162⟩,⟨(R u96 Z1456 96),Z5402,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,Z6966,Z2315,Z2315⟩,⟨Z3325,(R (R Z7662 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z380,Z4610,Z380,Z380⟩,⟨(R u96 Z1654 96),Z5701,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,Z7846,Z3620,Z3620⟩⟩,⟨⟨Z768,(R Z4931 u107 107),Z768,Z768⟩,⟨Z1925,Z5869,Z1925,Z1925⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7421 u77 77),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3876⟩,⟨⟨(R u32 Z1209 32),Z5097,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),Z6701,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3104 u116 116),(R Z7551 u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4470,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1522 32),Z5462,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),Z7034,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R (R Z7686 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z522,Z4672,Z522,Z522⟩,⟨Z1749,Z5736,Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z7330,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4992,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1966,(R Z6272 u116 116),Z1966,Z1966⟩,⟨(R u113 Z2930 113),(R Z7446 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3990⟩,⟨⟨(R u96 Z1244 96),Z5158,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,Z6777,Z2144,Z2144⟩,⟨Z3152,(R (R Z7577 u21 21) u85 85),Z3152,Z3152⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨Z35,Z4272,Z35,Z35⟩,⟨Z1380,(R Z5271 u107 107),Z1380,Z1380⟩,⟨Z2204,(R (R (R Z6823 u21 21) u85 85) u116 116),Z2204,Z2204⟩,⟨Z3207,Z7617,Z3207,Z3207⟩⟩,⟨⟨Z294,(R Z4530 u107 107),Z294,Z294⟩,⟨(R u32 Z1578 32),Z5502,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3467,(R Z7715 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R Z613 u74 74),Z4752,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1834,Z5797,Z1834,Z1834⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7353,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3760⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5028,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2016,(R (R Z6460 u21 21) u85 85),Z2016,Z2016⟩,⟨(R Z2998 u90 90),(R (R (R Z7509 u21 21) u82 82) u85 85),(R Z2998 u90 90),(R Z2998 u90 90)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4314,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 (R u26 Z1414 26) 32),Z5371,(R u32 (R u26 Z1414 26) 32),(R u32 (R u26 Z1414 26) 32)⟩,⟨(R u48 Z2261 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7649 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z347 u67 67),Z4578,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1634 32),(R Z5666 u107 107),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2456 48),Z7130,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3575,(R Z7748 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z695,Z4906,Z695,Z695⟩,⟨Z1880,Z5845,Z1880,Z1880⟩,⟨Z2782,(R Z7386 u116 116),Z2782,Z2782⟩,Z3860⟩,⟨⟨(R Z1173 u55 55),Z5064,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2045 48),Z6600,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,(R Z7528 u82 82),Z3052,Z3052⟩,Z4106⟩⟩,⟨⟨⟨Z182,Z4366,Z182,Z182⟩,⟨Z1485,Z5414,Z1485,Z1485⟩,⟨Z2327,(R (R Z6973 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3333,(R (R (R Z7667 u21 21) u85 85) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z405,(R Z4626 u107 107),Z405,Z405⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7313 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩,⟨⟨(R Z774 u77 77),(R Z4946 u107 107),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1934,(R Z5930 u116 116),Z1934,Z1934⟩,⟨Z2840,(R (R (R Z7426 u21 21) u77 77) u85 85),Z2840,Z2840⟩,Z3880⟩,⟨⟨(R u32 Z1216 32),Z5128,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,Z6729,Z2084,Z2084⟩,⟨Z3115,(R (R Z7556 u82 82) u116 116),Z3115,Z3115⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4482,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1533 32),Z5468,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z7066,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z7690 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z532,(R Z4682 u107 107),Z532,Z532⟩,⟨Z1760,Z5743,Z1760,Z1760⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7335 u21 21) u85 85),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3684⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4997,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1971,(R Z6344 u77 77),Z1971,Z1971⟩,⟨Z2946,(R Z7458 u77 77),Z2946,Z2946⟩,Z4010⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5164,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u10 Z2156 10),(R Z6796 u82 82),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3157,(R Z7581 u89 89),Z3157,Z3157⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4228,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u26 Z1316 26),Z5176,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2168,(R Z6804 u82 82),Z2168,Z2168⟩,⟨Z3181,(R Z7587 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z262,Z4496,Z262,Z262⟩,⟨(R u96 Z1549 96),Z5480,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3446,(R (R Z7699 u89 89) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z550,Z4704,Z550,Z550⟩,⟨(R u51 Z1775 51),Z5749,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u51 Z2634 51),(R (R Z7341 u21 21) u85 85),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3704⟩,⟨⟨Z992,Z5007,Z992,Z992⟩,⟨Z1990,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1990,Z1990⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7490 u82 82) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4282,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1396,Z5312,Z1396,Z1396⟩,⟨Z2212,(R (R Z6833 u89 89) u116 116),Z2212,Z2212⟩,⟨(R Z3233 u55 55),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z299,Z4550,Z299,Z299⟩,⟨(R u96 Z1599 96),Z5544,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3515,(R (R Z7721 u89 89) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z628,Z4767,Z628,Z628⟩,⟨Z1846,Z5813,Z1846,Z1846⟩,⟨Z2750,Z7361,Z2750,Z2750⟩,Z3823⟩,⟨⟨Z1095,(R Z5036 u107 107),Z1095,Z1095⟩,⟨Z2021,(R (R Z6484 u21 21) u85 85),Z2021,Z2021⟩,⟨(R u51 Z3016 51),(R (R Z7514 u82 82) u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4334,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 (R u26 Z1425 26) 32),Z5382,(R u32 (R u26 Z1425 26) 32),(R u32 (R u26 Z1425 26) 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7654 u21 21) u85 85) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z354,Z4590,Z354,Z354⟩,⟨(R u96 Z1644 96),Z5680,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),Z7150,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3613,Z7775,Z3613,Z3613⟩⟩,⟨⟨Z724,Z4914,Z724,Z724⟩,⟨Z1901,(R Z5862 u107 107),Z1901,Z1901⟩,⟨(R u119 Z2815 119),(R (R Z7403 u77 77) u82 82),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3866⟩,⟨⟨(R u119 Z1192 119),Z5083,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2061 112),Z6652,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3081,(R Z7537 u82 82),Z3081,Z3081⟩,Z4122⟩⟩,⟨⟨⟨Z187,Z4386,Z187,Z187⟩,⟨(R (R Z1515 u77 77) u89 89),Z5447,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2343 u77 77),(R Z6987 u89 89),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3352,(R (R (R Z7673 u21 21) u85 85) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),(R Z4650 u107 107),(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨Z1723,(R Z5719 u107 107),Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z7322,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3658⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4969,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1954,(R Z6080 u116 116),Z1954,Z1954⟩,⟨(R u119 Z2869 119),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3885⟩,⟨⟨(R u96 Z1229 96),Z5139,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u107 107),Z6766,(R Z2130 u107 107),(R Z2130 u107 107)⟩,⟨Z3134,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3134,Z3134⟩,(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,Z5192,Z1360,Z1360⟩,⟨Z2183,Z6811,Z2183,Z2183⟩,⟨Z3190,Z7598,Z3190,Z3190⟩⟩,⟨⟨Z283,Z4510,Z283,Z283⟩,⟨(R Z1570 u90 90),(R Z5488 u107 107),(R Z1570 u90 90),(R Z1570 u90 90)⟩,⟨(R u112 Z2385 112),(R Z7093 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,(R Z7705 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4714,(R (R Z563 u67 67) u107 107),(R (R Z563 u67 67) u107 107)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),(R Z5768 u107 107),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨Z2646,(R Z7345 u89 89),Z2646,Z2646⟩,Z3719⟩,⟨⟨Z1005,(R Z5015 u107 107),Z1005,Z1005⟩,⟨Z2004,(R (R Z6380 u82 82) u116 116),Z2004,Z2004⟩,⟨Z2984,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z2984,Z2984⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4294,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1406,Z5335,Z1406,Z1406⟩,⟨(R u48 Z2247 48),Z6839,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3248 119),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z310,Z4562,Z310,Z310⟩,⟨(R u96 Z1603 96),Z5570,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z7118 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3546,(R Z7726 u89 89),Z3546,Z3546⟩⟩,⟨⟨Z638,Z4861,Z638,Z638⟩,⟨(R Z1865 u116 116),Z5818,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2771,Z7369,Z2771,Z2771⟩,Z3830⟩,⟨⟨Z1141,(R Z5042 u107 107),Z1141,Z1141⟩,⟨Z2030,Z6541,Z2030,Z2030⟩,⟨Z3029,(R (R Z7519 u82 82) u89 89),Z3029,Z3029⟩,Z4086⟩⟩,⟨⟨⟨Z159,Z4344,Z159,Z159⟩,⟨(R u96 Z1444 96),Z5389,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R Z6954 u82 82),Z2312,Z2312⟩,⟨Z3319,(R (R Z7659 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z377,Z4602,Z377,Z377⟩,⟨(R u96 Z1649 96),Z5692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,(R Z7785 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z746,Z4920,Z746,Z746⟩,⟨Z1922,Z5866,Z1922,Z1922⟩,⟨(R u119 Z2823 119),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3873⟩,⟨⟨Z1201,Z5093,Z1201,Z1201⟩,⟨(R u112 Z2070 112),(R Z6668 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3099 u116 116),(R (R Z7546 u82 82) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4132⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4404,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1519,Z5455,Z1519,Z1519⟩,⟨(R Z2347 u77 77),Z7017,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3397,(R (R Z7680 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z512,Z4658,Z512,Z512⟩,⟨(R (R Z1735 u33 33) u50 50),Z5725,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7326 u116 116),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3666⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4974,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1958,(R Z6115 u82 82),Z1958,Z1958⟩,⟨(R u113 Z2921 113),(R (R Z7442 u77 77) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3978⟩,⟨⟨(R u96 Z1238 96),Z5150,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u107 107),Z6770,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3141,(R (R Z7573 u21 21) u85 85),Z3141,Z3141⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1374,Z5257,Z1374,Z1374⟩,⟨(R Z2187 u74 74),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3201,Z7613,Z3201,Z3201⟩⟩,⟨⟨Z289,Z4518,Z289,Z289⟩,⟨(R u32 Z1575 32),(R Z5495 u107 107),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z7101 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3463,(R Z7710 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z590,Z4730,Z590,Z590⟩,⟨Z1822,Z5785,Z1822,Z1822⟩,⟨(R u113 Z2712 113),(R Z7350 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩,⟨⟨Z1021,Z5022,Z1021,Z1021⟩,⟨(R u119 Z2013 119),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2995 u90 90),(R (R (R Z7505 u21 21) u82 82) u85 85),(R Z2995 u90 90),(R Z2995 u90 90)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4306,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1410 u89 89),Z5362,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6863 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3255 119),(R (R Z7644 u21 21) u85 85),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z336,Z4570,Z336,Z336⟩,⟨(R u96 Z1607 96),Z5656,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R Z7125 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3561,Z7733,Z3561,Z3561⟩⟩,⟨⟨Z671,Z4903,Z671,Z671⟩,⟨(R Z1870 u116 116),(R Z5838 u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2775,Z7375,Z2775,Z2775⟩,Z3854⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5050,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2039 48),Z6573,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3049 u107 107) u115 115),(R Z7523 u82 82),(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩,Z4096⟩⟩,⟨⟨⟨Z165,Z4354,Z165,Z165⟩,⟨(R u96 Z1457 96),(R Z5403 u107 107),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,Z6969,Z2318,Z2318⟩,⟨Z3326,(R (R Z7664 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z389,Z4614,Z389,Z389⟩,⟨(R u96 Z1656 96),Z5704,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3632⟩,⟨⟨(R Z771 u77 77),Z4935,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1929,Z5870,Z1929,Z1929⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3877⟩,⟨⟨(R u32 Z1210 32),Z5101,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),Z6712,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R (R Z7552 u82 82) u116 116),Z3105,Z3105⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4474,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 (R u26 Z1530 26) 32),Z5463,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u48 Z2351 48),Z7055,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3428,(R (R Z7687 u21 21) u85 85),Z3428,Z3428⟩⟩,⟨⟨Z529,(R Z4674 u107 107),Z529,Z529⟩,⟨Z1750,Z5737,Z1750,Z1750⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,Z3675⟩,⟨⟨Z936,Z4994,Z936,Z936⟩,⟨Z1968,(R (R (R Z6304 u21 21) u77 77) u85 85),Z1968,Z1968⟩,⟨(R u113 Z2933 113),(R Z7452 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3994⟩,⟨⟨(R u96 Z1245 96),(R Z5159 u107 107),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u10 Z2145 10),(R Z6793 u82 82),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3153,(R Z7578 u89 89),Z3153,Z3153⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4274,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1383,(R Z5292 u107 107),Z1383,Z1383⟩,⟨Z2205,(R (R Z6827 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3208,(R Z7621 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z295,Z4534,Z295,Z295⟩,⟨(R u32 Z1579 32),Z5505,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3488,(R Z7716 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R Z614 u74 74),Z4753,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1840,Z5800,Z1840,Z1840⟩,⟨(R u113 Z2724 113),Z7355,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3761⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5029,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u119 Z2017 119),(R (R Z6464 u21 21) u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2999,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2999,Z2999⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4322,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1418 32),Z5372,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),Z6923,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7650 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z348 u67 67),Z4582,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1636 32),Z5667,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),(R Z7131 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3577,Z7751,Z3577,Z3577⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4909,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5846,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2783,Z7395,Z2783,Z2783⟩,Z3861⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z5073,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u48 Z2047 48),(R Z6608 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3054,(R Z7530 u82 82),Z3054,Z3054⟩,Z4110⟩⟩,⟨⟨⟨Z183,Z4368,Z183,Z183⟩,⟨(R Z1488 u21 21),Z5417,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2332,(R (R Z6974 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3335,(R (R Z7668 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z447 65),Z4630,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7314 u82 82) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨Z775,Z4951,Z775,Z775⟩,⟨Z1948,Z5934,Z1948,Z1948⟩,⟨(R Z2861 u55 55),(R (R (R Z7427 u21 21) u77 77) u85 85),(R Z2861 u55 55),(R Z2861 u55 55)⟩,Z3881⟩,⟨⟨(R u32 Z1218 32),Z5129,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6732,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R Z7558 u82 82),Z3121,Z3121⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4484,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1534 32),Z5472,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,(R (R Z7691 u89 89) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R Z538 u9 9),(R Z4686 u107 107),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1761,Z5744,Z1761,Z1761⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7336 u21 21) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3697⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5000,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1972,(R Z6348 u77 77),Z1972,Z1972⟩,⟨Z2958,(R Z7460 u77 77),Z2958,Z2958⟩,Z4012⟩,⟨⟨(R u26 (R u10 Z1310 10) 26),Z5167,(R u26 (R u10 Z1310 10) 26),(R u26 (R u10 Z1310 10) 26)⟩,⟨Z2157,(R Z6797 u82 82),Z2157,Z2157⟩,⟨Z3158,(R (R Z7582 u89 89) u116 116),Z3158,Z3158⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4230 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 (R u10 Z1317 10) 26),Z5177,(R u26 (R u10 Z1317 10) 26),(R u26 (R u10 Z1317 10) 26)⟩,⟨Z2170,(R Z6807 u89 89),Z2170,Z2170⟩,⟨Z3182,Z7590,Z3182,Z3182⟩⟩,⟨⟨Z263,Z4498,Z263,Z263⟩,⟨(R u96 Z1559 96),Z5481,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),(R Z7085 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3447,(R Z7700 u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z559 u67 67),Z4706,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u51 Z1785 51),Z5750,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 Z2636 51),(R (R Z7342 u21 21) u85 85),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3706⟩,⟨⟨Z993,Z5010,Z993,Z993⟩,⟨(R Z1998 u55 55),(R (R Z6357 u82 82) u89 89),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2973,(R Z7491 u82 82),Z2973,Z2973⟩,(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1403,Z5318,Z1403,Z1403⟩,⟨Z2214,(R Z6836 u89 89),Z2214,Z2214⟩,⟨Z3234,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z300,Z4554,Z300,Z300⟩,⟨(R u96 Z1600 96),Z5552,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3528,(R (R Z7722 u89 89) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z632,Z4794,Z632,Z632⟩,⟨Z1848,Z5815,Z1848,Z1848⟩,⟨Z2754,(R Z7364 u116 116),Z2754,Z2754⟩,Z3826⟩,⟨⟨Z1114,Z5037,Z1114,Z1114⟩,⟨(R u119 Z2022 119),(R (R Z6488 u21 21) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3018,(R (R Z7515 u82 82) u89 89),Z3018,Z3018⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4336,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 (R u26 Z1426 26) 32),Z5383,(R u32 (R u26 Z1426 26) 32),(R u32 (R u26 Z1426 26) 32)⟩,⟨(R u112 Z2287 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7655 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z357,Z4594,Z357,Z357⟩,⟨(R u96 Z1645 96),Z5686,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),Z7166,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3614,(R Z7776 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z735,(R Z4915 u107 107),Z735,Z735⟩,⟨Z1906,Z5863,Z1906,Z1906⟩,⟨(R u119 Z2816 119),(R (R Z7404 u77 77) u82 82),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3868⟩,⟨⟨(R u119 Z1193 119),Z5090,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2064 112),(R Z6656 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3082,(R Z7539 u82 82),Z3082,Z3082⟩,Z4126⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4394,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5450,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z2344 u77 77),(R Z6990 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3393,(R (R (R Z7675 u21 21) u85 85) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u26 (R u10 Z476 10) 26),(R Z4652 u107 107),(R u26 (R u10 Z476 10) 26),(R u26 (R u10 Z476 10) 26)⟩,⟨Z1725,Z5720,Z1725,Z1725⟩,⟨(R u113 Z2518 113),Z7323,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4970,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1955,Z6084,Z1955,Z1955⟩,⟨(R u119 Z2870 119),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3886⟩,⟨⟨(R u96 Z1232 96),Z5140,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u107 107),(R (R Z6767 u21 21) u85 85),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3135,(R (R Z7569 u21 21) u85 85),Z3135,Z3135⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1362,Z5228,Z1362,Z1362⟩,⟨(R Z2184 u74 74),(R Z6812 u116 116),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3191,(R Z7599 u116 116),Z3191,Z3191⟩⟩,⟨⟨Z286,Z4512,Z286,Z286⟩,⟨Z1572,Z5489,Z1572,Z1572⟩,⟨(R u112 Z2386 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,(R (R Z7706 u89 89) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4718,(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨Z1818,Z5773,Z1818,Z1818⟩,⟨Z2647,(R Z7346 u89 89),Z2647,Z2647⟩,Z3721⟩,⟨⟨Z1010,Z5016,Z1010,Z1010⟩,⟨(R u119 Z2006 119),(R Z6393 u82 82),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2986,(R (R (R Z7502 u21 21) u82 82) u85 85),Z2986,Z2986⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4296,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1407 u89 89),Z5352,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2248 48),Z6841,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3249,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3249,Z3249⟩⟩,⟨⟨Z320,Z4564,Z320,Z320⟩,⟨(R u96 Z1604 96),Z5571,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R Z7120 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3557,(R Z7730 u89 89),Z3557,Z3557⟩⟩,⟨⟨(R Z639 u9 9),Z4875,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1867 u116 116),Z5822,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2772,Z7370,Z2772,Z2772⟩,Z3831⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5045 u107 107),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2032 48),Z6552,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3032,(R (R Z7520 u82 82) u89 89),Z3032,Z3032⟩,Z4088⟩⟩,⟨⟨⟨Z160,(R Z4346 u107 107),Z160,Z160⟩,⟨(R u96 Z1445 96),(R Z5397 u107 107),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z6956 u82 82),Z2313,Z2313⟩,⟨Z3321,(R (R Z7660 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z378,Z4604,Z378,Z378⟩,⟨(R u96 Z1651 96),(R Z5693 u107 107),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),(R Z7305 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,Z7794,Z3618,Z3618⟩⟩,⟨⟨Z747,Z4926,Z747,Z747⟩,⟨Z1923,Z5867,Z1923,Z1923⟩,⟨(R u119 Z2827 119),(R (R Z7412 u77 77) u89 89),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3874⟩,⟨⟨(R u32 Z1203 32),Z5095,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z6672 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3100 u116 116),(R Z7549 u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4134⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4414,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 (R u26 Z1520 26) 32),Z5457,(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨Z2348,(R Z7025 u116 116),Z2348,Z2348⟩,⟨Z3399,(R (R Z7681 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z518,Z4668,Z518,Z518⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5732 u107 107),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2553 113),Z7327,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4977,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1959,(R Z6148 u116 116),Z1959,Z1959⟩,⟨(R u113 Z2924 113),(R (R Z7443 u77 77) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3984⟩,⟨⟨(R u96 Z1241 96),Z5156,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z6773 u116 116),Z2136,Z2136⟩,⟨Z3145,(R (R Z7575 u21 21) u85 85),Z3145,Z3145⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4268,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨(R Z2188 u74 74),(R (R Z6819 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3202,Z7615,Z3202,Z3202⟩⟩,⟨⟨Z290,Z4522,Z290,Z290⟩,⟨(R u32 Z1576 32),(R Z5498 u107 107),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z7104,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3464,(R Z7711 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z600,Z4732,Z600,Z600⟩,⟨Z1828,Z5788,Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z7351 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨Z1023,Z5024,Z1023,Z1023⟩,⟨Z2014,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2014,Z2014⟩,⟨(R Z2996 u90 90),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R Z2996 u90 90),(R Z2996 u90 90)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4310,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1412 u89 89),Z5363,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6871 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3260,(R (R Z7645 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z341,Z4572,Z341,Z341⟩,⟨(R u96 Z1608 96),(R Z5657 u107 107),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R Z7126 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,Z7741,Z3566,Z3566⟩⟩,⟨⟨(R u10 Z676 10),Z4904,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1871,(R Z5841 u107 107),Z1871,Z1871⟩,⟨Z2776,Z7380,Z2776,Z2776⟩,Z3858⟩,⟨⟨(R Z1147 u82 82),Z5053,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2041 48),(R Z6580 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3050 u107 107) u115 115),(R Z7524 u82 82),(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩,(R Z4098 u107 107)⟩⟩,⟨⟨⟨Z179,Z4358,Z179,Z179⟩,⟨(R u96 Z1458 96),Z5410,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2319,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2319,Z2319⟩,⟨Z3327,(R (R Z7665 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z403,Z4616,Z403,Z403⟩,⟨(R u96 Z1657 96),Z5706,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z7311 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3633⟩,⟨⟨(R Z772 u77 77),Z4940,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1930,Z5871,Z1930,Z1930⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3878⟩,⟨⟨(R u32 Z1212 32),Z5104,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2079,(R (R Z6719 u21 21) u85 85),Z2079,Z2079⟩,⟨Z3108,(R (R Z7554 u82 82) u116 116),Z3108,Z3108⟩,Z4150⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4476,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 (R u26 Z1531 26) 32),Z5466,(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨(R u48 Z2352 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,(R Z7688 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z530,(R Z4676 u107 107),Z530,Z530⟩,⟨Z1753,(R Z5738 u107 107),Z1753,Z1753⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7333 u21 21) u85 85),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3677⟩,⟨⟨Z941,Z4995,Z941,Z941⟩,⟨Z1969,(R (R Z6328 u77 77) u116 116),Z1969,Z1969⟩,⟨(R u113 Z2936 113),(R Z7453 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4002⟩,⟨⟨(R u96 Z1247 96),Z5160,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u10 Z2146 10),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3155,(R Z7579 u89 89),Z3155,Z3155⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1385,Z5296,Z1385,Z1385⟩,⟨Z2209,(R (R Z6828 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3210,Z7624,Z3210,Z3210⟩⟩,⟨⟨Z296,Z4536,Z296,Z296⟩,⟨(R u32 Z1580 32),Z5508,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7717 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z617 u74 74),Z4757,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1843,Z5801,Z1843,Z1843⟩,⟨Z2734,(R Z7356 u116 116),Z2734,Z2734⟩,Z3762⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z5030 u107 107),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2018,(R (R Z6468 u21 21) u85 85),Z2018,Z2018⟩,⟨Z3005,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3005,Z3005⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1419 32),Z5375,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R Z6926 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7651 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z349 u67 67),Z4584,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1639 32),Z5671,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2459 48),Z7135,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3578,Z7752,Z3578,Z3578⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4910,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5849,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2784,Z7397,Z2784,Z2784⟩,Z3862⟩,⟨⟨(R u119 Z1181 119),Z5079,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2048 48),Z6628,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3075,(R (R Z7533 u82 82) u116 116),Z3075,Z3075⟩,Z4114⟩⟩,⟨⟨⟨Z184,Z4374,Z184,Z184⟩,⟨(R Z1490 u21 21),Z5422,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2333,(R (R Z6977 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3337,(R (R Z7670 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4634,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5716,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7317 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4959,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1950,Z5942,Z1950,Z1950⟩,⟨(R Z2864 u55 55),(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3882⟩,⟨⟨(R u32 Z1219 32),Z5131,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6734 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7559 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4486,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1535 32),Z5473,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R Z7694 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z539,(R Z4688 u107 107),Z539,Z539⟩,⟨Z1762,Z5745,Z1762,Z1762⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3699⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5001,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1974,(R Z6351 u82 82),Z1974,Z1974⟩,⟨(R u26 Z2959 26),(R Z7463 u77 77),(R u26 Z2959 26),(R u26 Z2959 26)⟩,Z4014⟩,⟨⟨(R u26 Z1312 26),Z5171,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2164,(R Z6799 u82 82),Z2164,Z2164⟩,⟨Z3163,(R Z7583 u89 89),Z3163,Z3163⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 (R u10 Z1327 10) 26),Z5186,(R u26 (R u10 Z1327 10) 26),(R u26 (R u10 Z1327 10) 26)⟩,⟨Z2176,Z6808,Z2176,Z2176⟩,⟨Z3184,(R Z7591 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z267,Z4502,Z267,Z267⟩,⟨(R u96 Z1560 96),(R Z5482 u107 107),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),(R Z7088 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3449,(R Z7702 u89 89),Z3449,Z3449⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4708,(R (R Z560 u67 67) u107 107),(R (R Z560 u67 67) u107 107)⟩,⟨(R (R Z1812 u107 107) u115 115),Z5751,(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u51 Z2638 51),(R Z7343 u89 89),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3710⟩,⟨⟨Z999,Z5011,Z999,Z999⟩,⟨(R Z2001 u55 55),(R (R Z6359 u82 82) u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2975,(R Z7494 u82 82),Z2975,Z2975⟩,Z4030⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4288,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1404,Z5322,Z1404,Z1404⟩,⟨Z2242,(R Z6837 u89 89),Z2242,Z2242⟩,⟨(R Z3235 u55 55),(R (R (R Z7636 u21 21) u85 85) u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z308,Z4556,Z308,Z308⟩,⟨(R u96 Z1601 96),(R Z5566 u107 107),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3540,(R Z7724 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z633,Z4812,Z633,Z633⟩,⟨Z1851,Z5816,Z1851,Z1851⟩,⟨Z2762,Z7367,Z2762,Z2762⟩,Z3827⟩,⟨⟨Z1121,Z5040,Z1121,Z1121⟩,⟨(R u119 Z2023 119),(R (R Z6492 u21 21) u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u51 Z3019 51),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4082⟩⟩,⟨⟨⟨Z141,Z4338,Z141,Z141⟩,⟨(R u32 Z1431 32),(R Z5384 u107 107),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2292 u107 107),(R Z6951 u82 82),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7657 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z374,Z4596,Z374,Z374⟩,⟨(R u96 Z1647 96),(R Z5687 u107 107),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R Z7294 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,Z7780,Z3615,Z3615⟩⟩,⟨⟨Z739,Z4916,Z739,Z739⟩,⟨Z1918,Z5864,Z1918,Z1918⟩,⟨(R u119 Z2821 119),(R (R Z7408 u77 77) u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3869⟩,⟨⟨(R u119 Z1194 119),Z5091,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2065 112),(R Z6664 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3088,(R Z7543 u82 82),Z3088,Z3088⟩,Z4128⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4398 u107 107),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5453,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R Z2345 u77 77),Z6993,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3394,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),Z4654,(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨Z1727,Z5723,Z1727,Z1727⟩,⟨(R u113 Z2519 113),Z7324,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4972,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1956,Z6092,Z1956,Z1956⟩,⟨(R u119 Z2876 119),(R (R Z7435 u77 77) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3974⟩,⟨⟨(R u96 Z1235 96),Z5141,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u107 107),(R Z6768 u89 89),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z3137,(R (R Z7570 u21 21) u85 85),Z3137,Z3137⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1371,Z5248,Z1371,Z1371⟩,⟨(R Z2185 u74 74),Z6815,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3192,Z7603,Z3192,Z3192⟩⟩,⟨⟨Z287,Z4514,Z287,Z287⟩,⟨(R u32 Z1573 32),Z5492,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z7096 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3460,(R Z7707 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,⟨Z2648,(R (R Z7347 u89 89) u116 116),Z2648,Z2648⟩,Z3722⟩,⟨⟨Z1013,Z5019,Z1013,Z1013⟩,⟨Z2007,Z6416,Z2007,Z2007⟩,⟨Z2993,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2993,Z2993⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4298,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1408 u89 89),Z5353,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6842 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3251 119),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z334,(R Z4566 u107 107),Z334,Z334⟩,⟨(R u96 Z1605 96),Z5579,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R (R Z7122 u89 89) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3559,(R Z7731 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R Z643 u9 9),(R Z4883 u107 107),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1868 u116 116),Z5834,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2773,(R Z7371 u116 116),Z2773,Z2773⟩,Z3832⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5046 u107 107),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2035 48),Z6557,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3046 u107 107) u115 115),(R (R Z7521 u82 82) u89 89),(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩,Z4090⟩⟩,⟨⟨⟨Z161,Z4350,Z161,Z161⟩,⟨(R u96 Z1446 96),Z5398,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z6957 u82 82),Z2314,Z2314⟩,⟨Z3323,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z379,Z4606,Z379,Z379⟩,⟨(R u96 Z1652 96),(R Z5697 u107 107),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R Z7307 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,Z7830,Z3619,Z3619⟩⟩,⟨⟨Z749,Z4930,Z749,Z749⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨(R u119 Z2833 119),(R Z7416 u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3875⟩,⟨⟨(R u32 Z1206 32),(R Z5096 u107 107),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),Z6680,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3103 u116 116),(R Z7550 u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4418,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),Z7029,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3424,(R (R Z7685 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z519,Z4670,Z519,Z519⟩,⟨(R (R Z1737 u33 33) u50 50),Z5733,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2554 113),Z7329,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3670⟩,⟨⟨(R u26 Z894 26),Z4991,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1960,(R (R Z6247 u21 21) u85 85),Z1960,Z1960⟩,⟨(R u113 Z2927 113),(R Z7445 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3986⟩,⟨⟨(R u96 Z1242 96),Z5157,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2138,Z6776,Z2138,Z2138⟩,⟨Z3147,(R (R Z7576 u21 21) u85 85),Z3147,Z3147⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4270,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1376,Z5265,Z1376,Z1376⟩,⟨Z2203,(R (R Z6820 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3206,Z7616,Z3206,Z3206⟩⟩,⟨⟨Z293,Z4526,Z293,Z293⟩,⟨(R u32 Z1577 32),Z5501,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2401,Z7106,Z2401,Z2401⟩,⟨Z3465,(R (R Z7712 u89 89) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z601,Z4744,Z601,Z601⟩,⟨Z1830,(R Z5796 u107 107),Z1830,Z1830⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7352 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3759⟩,⟨⟨(R Z1036 u82 82),Z5027,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u119 Z2015 119),(R (R Z6456 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2997 u90 90),(R (R (R Z7507 u21 21) u82 82) u85 85),(R Z2997 u90 90),(R Z2997 u90 90)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4312,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R Z6872 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3264,(R (R (R Z7646 u21 21) u85 85) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z346,Z4574,Z346,Z346⟩,⟨(R u32 Z1630 32),Z5665,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2437 112),(R Z7127 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,Z7747,Z3572,Z3572⟩⟩,⟨⟨(R u10 Z677 10),Z4905,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1873,(R Z5842 u107 107),Z1873,Z1873⟩,⟨Z2781,Z7381,Z2781,Z2781⟩,Z3859⟩,⟨⟨Z1148,Z5056,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z6589,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3051 u107 107) u115 115),(R (R Z7525 u82 82) u116 116),(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩,Z4102⟩⟩,⟨⟨⟨Z181,Z4362,Z181,Z181⟩,⟨Z1466,Z5411,Z1466,Z1466⟩,⟨Z2326,(R (R Z6972 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3331,(R (R Z7666 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z404,Z4622,Z404,Z404⟩,⟨(R u96 Z1658 96),Z5707,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2507 113),(R Z7312 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩,⟨⟨(R Z773 u77 77),Z4945,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1931,Z5872,Z1931,Z1931⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3879⟩,⟨⟨(R u32 Z1215 32),Z5127,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z6726,Z2083,Z2083⟩,⟨Z3109,(R (R Z7555 u82 82) u116 116),Z3109,Z3109⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4478,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 (R u26 Z1532 26) 32),(R Z5467 u107 107),(R u32 (R u26 Z1532 26) 32),(R u32 (R u26 Z1532 26) 32)⟩,⟨(R u48 Z2359 48),(R Z7057 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,(R Z7689 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z531,(R Z4678 u107 107),Z531,Z531⟩,⟨Z1759,(R Z5742 u107 107),Z1759,Z1759⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7334 u21 21) u85 85),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3680⟩,⟨⟨Z967,(R Z4996 u107 107),Z967,Z967⟩,⟨Z1970,(R Z6340 u77 77),Z1970,Z1970⟩,⟨(R Z2942 u89 89),(R Z7454 u77 77),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4006⟩,⟨⟨(R u26 Z1255 26),Z5163,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2153,(R (R Z6795 u82 82) u89 89),Z2153,Z2153⟩,⟨Z3156,(R Z7580 u89 89),Z3156,Z3156⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4278,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨Z2210,(R Z6829 u89 89),Z2210,Z2210⟩,⟨Z3211,Z7626,Z3211,Z3211⟩⟩,⟨⟨Z297,Z4538,Z297,Z297⟩,⟨(R u32 Z1581 32),Z5535,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3510,(R (R Z7718 u89 89) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z621,Z4761,Z621,Z621⟩,⟨Z1844,Z5809,Z1844,Z1844⟩,⟨Z2748,Z7359,Z2748,Z2748⟩,Z3763⟩,⟨⟨(R Z1040 u116 116),Z5034,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u119 Z2019 119),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3006,(R (R Z7512 u82 82) u89 89),Z3006,Z3006⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4330,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1420 32),Z5377,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7652 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z352 u67 67),Z4586,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1642 32),Z5673,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2460 48),Z7136,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3579,Z7753,Z3579,Z3579⟩⟩,⟨⟨(R Z721 u77 77),Z4911,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5852,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2785,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z2785,Z2785⟩,Z3863⟩,⟨⟨(R u119 Z1184 119),Z5080,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2050 48),(R Z6632 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3077,(R Z7534 u82 82),Z3077,Z3077⟩,Z4118⟩⟩,⟨⟨⟨Z185,Z4378,Z185,Z185⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5444,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2335,(R (R Z6980 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3339,(R (R Z7671 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),Z4642,(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5717,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7318 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4960 u107 107),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1951,(R Z6008 u116 116),Z1951,Z1951⟩,⟨(R Z2865 u55 55),(R (R (R Z7429 u21 21) u77 77) u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3883⟩,⟨⟨(R u32 Z1221 32),Z5137,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6735,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7565 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4164⟩⟩,⟨⟨⟨Z247,(R Z4490 u107 107),Z247,Z247⟩,⟨(R u96 Z1547 96),Z5474,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),(R Z7082 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3439,(R Z7695 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z541,(R Z4690 u107 107),Z541,Z541⟩,⟨Z1763,Z5746,Z1763,Z1763⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7338 u21 21) u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3701⟩,⟨⟨Z989,Z5005,Z989,Z989⟩,⟨Z1976,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1976,Z1976⟩,⟨(R u26 Z2962 26),(R Z7482 u77 77),(R u26 Z2962 26),(R u26 Z2962 26)⟩,Z4016⟩,⟨⟨(R u26 (R u10 Z1313 10) 26),(R Z5172 u107 107),(R u26 (R u10 Z1313 10) 26),(R u26 (R u10 Z1313 10) 26)⟩,⟨Z2165,(R (R Z6800 u82 82) u116 116),Z2165,Z2165⟩,⟨Z3164,(R Z7585 u89 89),Z3164,Z3164⟩,Z4222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23710 ok23710)
